
import math

def mod_inverse(a, p):
    """Нахождение обратного элемента в GF(p) для a"""
    t0, t1 = 0, 1
    r0, r1 = p, a
    while r1 != 0:
        q = r0 // r1
        t0, t1 = t1, (t0 - q * t1) % p
        r0, r1 = r1, (r0 - q * r1) % p
    if r0 != 1:
        raise ValueError("Обратный элемент не существует")
    return t0

def poly_add(p, poly1, poly2):
    """Сложение многочленов в GF(p)"""
    n = max(len(poly1), len(poly2))
    res = [0] * n
    for i in range(n):
        a = poly1[i] if i < len(poly1) else 0
        b = poly2[i] if i < len(poly2) else 0
        res[i] = (a + b) % p
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res

def poly_sub(p, poly1, poly2):
    """Вычитание многочленов в GF(p)"""
    n = max(len(poly1), len(poly2))
    res = [0] * n
    for i in range(n):
        a = poly1[i] if i < len(poly1) else 0
        b = poly2[i] if i < len(poly2) else 0
        res[i] = (a - b) % p
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res

def poly_mul(p, poly1, poly2):
    """Умножение многочленов в GF(p)"""
    deg1 = len(poly1) - 1
    deg2 = len(poly2) - 1
    res_deg = deg1 + deg2
    res = [0] * (res_deg + 1)
    for i in range(len(poly1)):
        for j in range(len(poly2)):
            res[i+j] = (res[i+j] + poly1[i] * poly2[j]) % p
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res

def poly_divmod(p, a, b):
    """Деление многочленов в GF(p) с остатком"""
    a = a[:]
    b = b[:]
    while len(b) > 0 and b[-1] == 0:
        b.pop()
    if len(b) == 0:
        raise ZeroDivisionError("Деление на нулевой многочлен")
    deg_a = len(a) - 1
    deg_b = len(b) - 1
    if deg_a < deg_b:
        return [0], a
    quotient = [0] * (deg_a - deg_b + 1)
    for i in range(deg_a - deg_b, -1, -1):
        if len(a) < deg_b + i + 1:
            break
        factor = (a[deg_b + i] * mod_inverse(b[deg_b], p)) % p
        quotient[i] = factor
        for j in range(deg_b + 1):
            if i + j < len(a):
                a[i + j] = (a[i + j] - factor * b[j]) % p
        while len(a) > 0 and a[-1] == 0:
            a.pop()
    return quotient, a

def poly_extended_euclid(p, a, b):
    """Расширенный алгоритм Евклида для многочленов в GF(p)"""
    r0, r1 = a, b
    s0, s1 = [1], [0]
    t0, t1 = [0], [1]
    while r1 != [0]:
        q, r2 = poly_divmod(p, r0, r1)
        s2 = poly_sub(p, s0, poly_mul(p, q, s1))
        t2 = poly_sub(p, t0, poly_mul(p, q, t1))
        r0, s0, t0 = r1, s1, t1
        r1, s1, t1 = r2, s2, t2
    return r0, s0, t0

def parse_poly(poly_str, p):
    """Парсинг строки многочлена в список коэффициентов от старшей к младшей"""
    s = poly_str.replace(' ', '')
    if not s:
        return [1]
    terms = []
    current_term = ''
    sign = 1
    if s[0] not in ['+', '-']:
        s = '+' + s
    for char in s:
        if char in ['+', '-']:
            if current_term:
                terms.append((sign, current_term))
                current_term = ''
            sign = 1 if char == '+' else -1
        else:
            current_term += char
    if current_term:
        terms.append((sign, current_term))
    
    coeff_dict = {}
    max_deg = 0
    for sign, term in terms:
        if 'x' in term:
            parts = term.split('x')
            coef_str = parts[0]
            deg_str = parts[1] if len(parts) > 1 else ''
            if coef_str == '':
                coef = 1
            else:
                coef = int(coef_str)
            if deg_str == '':
                deg = 1
            else:
                deg = int(deg_str)
            max_deg = max(max_deg, deg)
            coef = sign * coef
            if deg in coeff_dict:
                coeff_dict[deg] = (coeff_dict[deg] + coef) % p
            else:
                coeff_dict[deg] = coef % p
        else:
            coef = int(term) if term != '' else 1
            coef = sign * coef
            deg = 0
            max_deg = max(max_deg, deg)
            if deg in coeff_dict:
                coeff_dict[deg] = (coeff_dict[deg] + coef) % p
            else:
                coeff_dict[deg] = coef % p
                
    coeffs_list = [0] * (max_deg + 1)
    for deg, coef in coeff_dict.items():
        coeffs_list[deg] = coef
    return coeffs_list[::-1]

def format_poly_as_v(poly, p):
    """Форматирование многочлена в виде суммы степеней v"""
    terms = []
    for i in range(len(poly)):
        if poly[i] != 0:
            if i == 0:
                terms.append("1")
            elif p == 2:
                # Для двоичных полей коэффициенты всегда 0 или 1
                terms.append(f"v{i}")
            else:
                # Для недвоичных полей учитываем коэффициент
                terms.append(f"{poly[i]}v{i}" if poly[i] != 1 else f"v{i}")
    
    if not terms:
        return "0"
    
    # Сортируем по убыванию степени для красивого вывода
    terms.sort(key=lambda x: int(x.split('v')[1]) if 'v' in x else 0, reverse=True)
    
    return " + ".join(terms)

class GFExtension:
    """Класс для работы с расширенными полями Галуа GF(p^m)"""
    def __init__(self, p, m, irreducible_poly):
        self.p = p
        self.m = m
        self.irreducible_poly = irreducible_poly[::-1]
        if self.irreducible_poly[-1] == 0:
            raise ValueError("Старший коэффициент неприводимого многочлена не может быть нулем")
        self.order = p**m - 1
        
        # Создаем таблицу соответствия степеней v и многочленов
        self.power_to_poly_table = {}
        self.poly_to_power_table = {}
        self.build_power_tables()

    def build_power_tables(self):
        """Построение таблиц соответствия между степенями v и многочленами"""
        # v^0 = 1
        self.power_to_poly_table[0] = [1] + [0] * (self.m - 1)
        self.poly_to_power_table[tuple([1] + [0] * (self.m - 1))] = 0
        
        # v^1 = x
        v1 = [0, 1] + [0] * (self.m - 2)
        self.power_to_poly_table[1] = v1
        self.poly_to_power_table[tuple(v1)] = 1
        
        # Вычисляем остальные степени
        current = v1[:]
        for i in range(2, self.order):
            current = self.mul(current, v1)
            self.power_to_poly_table[i] = current
            self.poly_to_power_table[tuple(current)] = i

    def add(self, poly1, poly2):
        poly1 = poly1 + [0] * (self.m - len(poly1))
        poly2 = poly2 + [0] * (self.m - len(poly2))
        res = [0] * self.m
        for i in range(self.m):
            res[i] = (poly1[i] + poly2[i]) % self.p
        return res

    def sub(self, poly1, poly2):
        poly1 = poly1 + [0] * (self.m - len(poly1))
        poly2 = poly2 + [0] * (self.m - len(poly2))
        res = [0] * self.m
        for i in range(self.m):
            res[i] = (poly1[i] - poly2[i]) % self.p
        return res

    def mul(self, poly1, poly2):
        product = poly_mul(self.p, poly1, poly2)
        _, remainder = poly_divmod(self.p, product, self.irreducible_poly)
        if len(remainder) < self.m:
            remainder = remainder + [0] * (self.m - len(remainder))
        return remainder

    def inv(self, poly):
        if all(coef == 0 for coef in poly):
            raise ValueError("Обратный элемент к нулю не существует")
        d, s, t = poly_extended_euclid(self.p, poly, self.irreducible_poly)
        if d == [1]:
            _, s_reduced = poly_divmod(self.p, s, self.irreducible_poly)
            if len(s_reduced) < self.m:
                s_reduced = s_reduced + [0] * (self.m - len(s_reduced))
            return s_reduced
        else:
            raise ValueError("Обратный элемент не существует")

    def div(self, poly1, poly2):
        inv_poly2 = self.inv(poly2)
        return self.mul(poly1, inv_poly2)

    def power_to_poly(self, k):
        """Преобразование степени v^k в многочлен"""
        k = k % self.order
        return self.power_to_poly_table[k]

    def poly_to_power(self, poly):
        """Преобразование многочлена в степень v^k"""
        poly_tuple = tuple(poly + [0] * (self.m - len(poly)))
        return self.poly_to_power_table.get(poly_tuple, None)

    def format_result(self, poly):
        """Красивый вывод результата в виде суммы степеней v"""
        if all(coef == 0 for coef in poly):
            return "0"
        
        # Пытаемся найти соответствующую степень v
        power = self.poly_to_power(poly)
        if power is not None:
            return f"v{power}"
        
        # Если не нашли, выводим как сумму степеней v
        return format_poly_as_v(poly, self.p)

def prime_field_arithmetic(p, i, j, op):
    """Арифметика в простом поле GF(p)"""
    if op == '+':
        return (i + j) % p
    elif op == '-':
        return (i - j) % p
    elif op == '*':
        return (i * j) % p
    elif op == '/':
        inv_j = mod_inverse(j, p)
        return (i * inv_j) % p

def main():
    print("Арифметика в полях Галуа")
    print("=" * 40)
    print("Выберите тип поля:")
    print("1 - Простое поле GF(p)")
    print("2 - Расширенное поле GF(p^m)")
    choice = input("Введите 1 или 2: ")

    if choice == '1':
        print("\n--- Простое поле GF(p) ---")
        p = int(input("Введите простое число p: "))
        i = int(input("Введите первый элемент i: "))
        j = int(input("Введите второй элемент j: "))
        op = input("Введите операцию (+, -, *, /): ")
        try:
            result = prime_field_arithmetic(p, i, j, op)
            print(f"\nРезультат: {i} {op} {j} = {result} (mod {p})")
        except Exception as e:
            print(f"Ошибка: {e}")

    elif choice == '2':
        print("\n--- Расширенное поле GF(p^m) ---")
        p = int(input("Введите p: "))
        m = int(input("Введите m: "))
        print("Введите неприводимый многочлен (например, 'x5 + x2 + 1'):")
        poly_str = input().strip()
        try:
            irreducible_poly = parse_poly(poly_str, p)
            field = GFExtension(p, m, irreducible_poly)
            print(f"Создано поле GF({p}^{m}) с многочленом {poly_str}")
        except Exception as e:
            print(f"Ошибка при создании поля: {e}")
            return

        print("\nВведите первый элемент (например, 'v1' или 'v7'):")
        i_str = input().strip().lower()
        try:
            if i_str.startswith('v'):
                k = int(i_str[1:])
                poly1 = field.power_to_poly(k)
                i_pretty = f"v{k}"
            else:
                poly_list = parse_poly(i_str, p)
                poly1 = poly_list[::-1]
                i_pretty = field.format_result(poly1)
        except Exception as e:
            print(f"Ошибка при обработке первого элемента: {e}")
            return

        print("Введите второй элемент (например, 'v1' или 'v7'):")
        j_str = input().strip().lower()
        try:
            if j_str.startswith('v'):
                k = int(j_str[1:])
                poly2 = field.power_to_poly(k)
                j_pretty = f"v{k}"
            else:
                poly_list = parse_poly(j_str, p)
                poly2 = poly_list[::-1]
                j_pretty = field.format_result(poly2)
        except Exception as e:
            print(f"Ошибка при обработке второго элемента: {e}")
            return

        op = input("Введите операцию (+, -, *, /): ")

        try:
            if op == '+':
                result = field.add(poly1, poly2)
                op_symbol = "+"
            elif op == '-':
                result = field.sub(poly1, poly2)
                op_symbol = "-"
            elif op == '*':
                result = field.mul(poly1, poly2)
                op_symbol = "×"
            elif op == '/':
                result = field.div(poly1, poly2)
                op_symbol = "÷"
            else:
                print("Неизвестная операция")
                return
            
            result_pretty = field.format_result(result)
            
            print("\n" + "=" * 50)
            print("РЕЗУЛЬТАТ:")
            print(f"{i_pretty} {op_symbol} {j_pretty} = {result_pretty}")
            print("=" * 50)
            
            # Дополнительная информация
            print("\nДополнительная информация:")
            print(f"Первый элемент (многочлен): {format_poly_as_v(poly1, p)}")
            print(f"Второй элемент (многочлен): {format_poly_as_v(poly2, p)}")
            print(f"Результат (многочлен): {format_poly_as_v(result, p)}")
            print(f"Коэффициенты результата: {result}")
            
        except Exception as e:
            print(f"Ошибка при выполнении операции: {e}")

    else:
        print("Неверный выбор")

if __name__ == "__main__":
    main()
