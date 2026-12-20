import VerifiedTalmud.Catalog
/-! 26b:1, 26b:2. Following Rabbi Yoḥanan’s joint ownership case, take the first dedication of half as conveying value sanctity. Its lasting deferral after dedication of the rest rules out excluding that class. Use the reading of living animals in the aligned explanation and retain the parenthesized word in the original. The initial dedication of a living half share fits all three descriptions. Excluding any one blocks the predicted deferral. -/
namespace Talmud.DeferredFromTheFirstHalf
open Catalog

def paragraph1 : List String := ["כיוצא", "בה", "שמע", "מינה", "תלת", "ש\"מ", "קדושת", "דמים", "נדחה"]
def paragraph2 : List String := ["וש\"מ", "בעלי", "(מומין)", "נדחין", "ושמע", "מינה", "דיחוי", "מעיקרו", "הוי", "דיחוי"]
def context26ap15 : List String := ["אמר", "רבי", "יוחנן", "בהמה", "של", "שני", "שותפים", "הקדיש", "חציה", "שלו", "וחזר", "ולקח", "חציה", "אחרת", "והקדישה", "קדושה", "ואינה", "קריבה", "ועושה", "תמורה", "ותמורתה"]
def words : List String := paragraph1 ++ paragraph2

def blocked (value living initial : Bool) (admitValue admitLiving admitInitial : Bool) :=
  (!value || admitValue) && (!living || admitLiving) && (!initial || admitInitial)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context26ap15.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem halfShare (l i a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context26ap15.drop 15).take 5 = ["קדושה", "ואינה", "קריבה", "ועושה", "תמורה"] ∧
     (words.drop 0).take 9 = ["כיוצא", "בה", "שמע", "מינה", "תלת", "ש\"מ", "קדושת", "דמים", "נדחה"]) ∧
    (blocked true l i false a b = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> cases a <;> cases b <;> decide

theorem allThreeInferences (a b c : Bool) :
    ((context26ap15.drop 15).take 5 = ["קדושה", "ואינה", "קריבה", "ועושה", "תמורה"] ∧
     (words.drop 13).take 6 = ["ושמע", "מינה", "דיחוי", "מעיקרו", "הוי", "דיחוי"]) ∧
    (blocked true true true a b c = true ↔ a = true ∧ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.DeferredFromTheFirstHalf
