import VerifiedTalmud.Catalog
/-! 14b:19–21. The first flag marks carrying by walking, the second carrying by a fit priest. The blood must go back to a fit priest. Ulla, citing Rabbi Yoḥanan (abbreviated א"ר and not modeled), rules that carrying without walking is not carrying. -/
namespace Talmud.CarryingWithoutWalking
open Catalog

def paragraph19 : List String := ["ת\"ש", "קבל", "הכשר", "ונתן", "לפסול", "יחזיר", "לכשר"]
def paragraph20 : List String := ["אימא", "יחזור", "הכשר", "ויקבלה"]
def paragraph21 : List String := ["איתמר", "אמר", "עולא", "א\"ר", "יוחנן", "הולכה", "שלא", "ברגל", "לא", "שמה", "הולכה"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev validCarry (onFoot byFitPriest : Bool) := onFoot && byFitPriest

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 12).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 1).take 6 = ["קבל", "הכשר", "ונתן", "לפסול", "יחזיר", "לכשר"]) ∧
    (validCarry o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o f : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 16).take 6 = ["הולכה", "שלא", "ברגל", "לא", "שמה", "הולכה"]) ∧
    (validCarry false f = false ∧ (validCarry o f = true ↔ (o = true ∧ f = true))) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

end Talmud.CarryingWithoutWalking
