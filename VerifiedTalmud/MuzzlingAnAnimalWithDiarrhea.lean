import VerifiedTalmud.Catalog
/-! 90a:12–13. The first flag selects the reason for the prohibition (benefit to the animal or its distress at seeing food), the second marks that eating benefits it, the third that it sees the food. An animal that eats and suffers diarrhea sees the food but gains nothing, so the two reasons diverge. The flags are as above. From Rabbi Shimon ben Yohai’s vetches, which are good for the animal, Rav Sheshet concludes that the reason is benefit; so the animal with diarrhea may be muzzled, while one that benefits may not. The text spells the name בן יוחי. -/
namespace Talmud.MuzzlingAnAnimalWithDiarrhea
open Catalog

def paragraph12 : List String := ["בעו", "מיניה", "מרב", "ששת", "היתה", "אוכלת", "ומתרזת", "מהו", "משום", "דמעלי", "לה", "הוא", "והא", "לא", "מעלי", "לה", "או", "דלמא", "דחזיא", "ומצטערא", "והא", "חזיא", "ומצטערא"]
def paragraph13 : List String := ["אמר", "להו", "רב", "ששת", "תניתוה", "רבי", "שמעון", "בן", "יוחי", "אומר", "מביא", "כרשינים", "ותולה", "לה", "שהכרשינים", "יפות", "לה", "מן", "הכל", "שמע", "מינה", "משום", "דמעלי", "לה", "הוא", "שמע", "מינה"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayNotMuzzle (byBenefit benefits seesFood : Bool) := if byBenefit then benefits else seesFood

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 2).take 3 = ["מרב", "ששת", "היתה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 29).take 4 = ["שמעון", "בן", "יוחי", "אומר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 4 = ["היתה", "אוכלת", "ומתרזת", "מהו"]) ∧
    (mayNotMuzzle true false true = false ∧ mayNotMuzzle false false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 42).take 8 = ["שמע", "מינה", "משום", "דמעלי", "לה", "הוא", "שמע", "מינה"]) ∧
    (mayNotMuzzle true false s = false ∧ mayNotMuzzle true true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MuzzlingAnAnimalWithDiarrhea
