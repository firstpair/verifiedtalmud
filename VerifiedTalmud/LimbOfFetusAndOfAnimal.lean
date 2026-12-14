import VerifiedTalmud.Catalog
/-! 73a:15–16. The flag marks a limb of the fetus. The first view, of Reish Lakish, whose name is abbreviated here, extends the dispute to both. Rabbi Yoḥanan limits the dispute to a limb of the fetus. -/
namespace Talmud.LimbOfFetusAndOfAnimal
open Catalog

def paragraph15 : List String := ["אמר", "רשב\"ל", "כמחלוקת", "בעוברין", "כך", "מחלוקת", "באיברין"]
def paragraph16 : List String := ["ורבי", "יוחנן", "אמר", "מחלוקת", "באבר", "דעובר", "אבל", "באבר", "דבהמה", "דברי", "הכל", "שחיטה", "עושה", "ניפול"]

def words : List String := paragraph15 ++ paragraph16
abbrev disputedFirst (fetal : Bool) := true
abbrev disputedSecond (fetal : Bool) := fetal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 3 = ["ורבי", "יוחנן", "אמר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 5 = ["כמחלוקת", "בעוברין", "כך", "מחלוקת", "באיברין"]) ∧
    (disputedFirst f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 8 = ["מחלוקת", "באבר", "דעובר", "אבל", "באבר", "דבהמה", "דברי", "הכל"]) ∧
    (disputedSecond f = disputedFirst f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LimbOfFetusAndOfAnimal
