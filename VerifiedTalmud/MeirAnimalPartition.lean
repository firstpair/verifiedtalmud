import VerifiedTalmud.Catalog
/-! 44a:11–12. A true flag marks an animal used as a partition. A person or utensils are the other case. The flag selects Rabbi Eliezer’s view as the framework for Rabbi Meir’s statement. -/
namespace Talmud.MeirAnimalPartition
open Catalog

def paragraph11 : List String := ["ותיסברא", "אימר", "דשמעת", "ליה", "לרבי", "מאיר", "בהמה", "אדם", "וכלים", "מי", "שמעת", "ליה"]
def paragraph12 : List String := ["ותו", "רבי", "מאיר", "אליבא", "דמאן", "אי", "אליבא", "דרבי", "אליעזר", "להוסיף", "נמי", "אסר"]

def words : List String := paragraph11 ++ paragraph12
abbrev attested (isAnimal : Bool) := isAnimal
abbrev mayAdd (eliezer : Bool) := !eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 1 = ["מאיר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 20).take 1 = ["אליעזר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 11 = ["אימר", "דשמעת", "ליה", "לרבי", "מאיר", "בהמה", "אדם", "וכלים", "מי", "שמעת", "ליה"]) ∧
    (attested a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 7 = ["אי", "אליבא", "דרבי", "אליעזר", "להוסיף", "נמי", "אסר"]) ∧
    (mayAdd e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MeirAnimalPartition
