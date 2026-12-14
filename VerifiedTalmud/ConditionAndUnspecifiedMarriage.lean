import VerifiedTalmud.Catalog
/-! 110a:1–2. Shmuel holds that intercourse is performed on the basis of the first betrothal, so it adds nothing. The second flag marks that the condition was not met. Rav requires a bill of divorce; Shmuel does not. -/
namespace Talmud.ConditionAndUnspecifiedMarriage
open Catalog

def paragraph1 : List String := ["מאי", "לאו", "דלא", "בעל", "לא", "דבעל", "אי", "דבעל", "מאי", "טעמא", "דשמואל", "קסבר", "כל", "הבועל", "על", "דעת", "קדושין", "הראשונים", "הוא", "בועל"]
def paragraph2 : List String := ["והא", "פליגי", "בה", "חדא", "זימנא", "דאיתמר", "קדשה", "על", "תנאי", "וכנסה", "סתם", "רב", "אמר", "צריכה", "הימנו", "גט", "ושמואל", "אמר", "אינה", "צריכה", "הימנו", "גט"]

def words : List String := paragraph1 ++ paragraph2
abbrev newBetrothal (intercourse onFirstIntent : Bool) := intercourse && !onFirstIntent
abbrev needsGet (followsRav conditionUnmet : Bool) := followsRav || !conditionUnmet

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 2 = ["טעמא", "דשמואל"]) else
  if p = «rav» then decide ((words.drop 31).take 3 = ["רב", "אמר", "צריכה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 8 = ["כל", "הבועל", "על", "דעת", "קדושין", "הראשונים", "הוא", "בועל"]) ∧
    (newBetrothal true f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 31).take 11 = ["רב", "אמר", "צריכה", "הימנו", "גט", "ושמואל", "אמר", "אינה", "צריכה", "הימנו", "גט"]) ∧
    (needsGet r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ConditionAndUnspecifiedMarriage
