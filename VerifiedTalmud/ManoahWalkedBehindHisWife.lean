import VerifiedTalmud.Catalog
/-! 61a:20–22. The first flag marks the man walking ahead, the second that the woman is his own wife, which changes nothing. The first flag marks walking behind, the second that it was behind his wife. The baraita before it says that even Torah like Moses’ does not save one who counts money to look at a woman. -/
namespace Talmud.ManoahWalkedBehindHisWife
open Catalog

def paragraph20 : List String := ["ולמאן", "דאמר", "פרצוף", "הי", "מינייהו", "סגי", "ברישא", "אמר", "רב", "נחמן", "בר", "יצחק", "מסתברא", "דגברא", "סגי", "ברישא", "דתניא", "לא", "יהלך", "אדם", "אחורי", "אשה", "בדרך", "ואפי'", "אשתו", "נזדמנה", "לו", "על", "הגשר", "יסלקנה", "לצדדין", "וכל", "העובר", "אחורי", "אשה", "בנהר", "אין", "לו", "חלק", "לעולם", "הבא"]
def paragraph21 : List String := ["תנו", "רבנן", "המרצה", "מעות", "לאשה", "מידו", "לידה", "כדי", "להסתכל", "בה", "אפילו", "יש", "בידו", "תורה", "ומעשים", "טובים", "כמשה", "רבינו", "לא", "ינקה", "מדינה", "של", "גיהנם", "שנאמר", "(משלי", "יא,", "כא)", "יד", "ליד", "לא", "ינקה", "רע", "לא", "ינקה", "מדינה", "של", "גיהנם"]
def paragraph22 : List String := ["א\"ר", "נחמן", "מנוח", "עם", "הארץ", "היה", "דכתיב", "(שופטים", "יג,", "יא)", "וילך", "מנוח", "אחרי", "אשתו"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev properOrder (manAhead _hisWife : Bool) := manAhead
abbrev ignoramusSign (walkedBehind ofWife : Bool) := walkedBehind && ofWife

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 9).take 4 = ["נחמן", "בר", "יצחק", "מסתברא"]) else
  if p = «moses» then decide ((words.drop 57).take 2 = ["כמשה", "רבינו"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 79).take 3 = ["נחמן", "מנוח", "עם"]) else
  if p = «manoah» then decide ((words.drop 80).take 3 = ["מנוח", "עם", "הארץ"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «moses» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «manoah» = true ∧
     (words.drop 17).take 8 = ["לא", "יהלך", "אדם", "אחורי", "אשה", "בדרך", "ואפי'", "אשתו"]) ∧
    (properOrder false w = false ∧ properOrder true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «moses» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «manoah» = true ∧
     (words.drop 88).take 4 = ["וילך", "מנוח", "אחרי", "אשתו"]) ∧
    (ignoramusSign true true = true ∧ ignoramusSign false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ManoahWalkedBehindHisWife
