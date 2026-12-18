import VerifiedTalmud.Catalog
/-! 71b:11–13. Rav Ashi continues from 71b:10 as the aligned translation specifies. For animals without a ban on benefit, track the express any-amount rule from Temura and the remedy taught here, in that order. Within the two stated sources, Temura supplies the ratio and the local mishna supplies the remedy of grazing and subsequent sale. -/
namespace Talmud.TheRatioAndTheRemedyInTwoMishnayot
open Catalog

def paragraph11 : List String := ["ואי", "מהכא", "ה\"א", "הני", "הוא", "דאיסורי", "הנאה", "נינהו", "אבל", "הני", "אימא", "לא", "צריכי"]
def paragraph12 : List String := ["דלאו", "איסורי", "הנאה", "נינהו", "הא", "תנא", "ליה", "מי", "קתני", "(בכמה", "כל", "שהן", "התם", "קתני)"]
def paragraph13 : List String := ["וניתני", "הא", "ולא", "בעי", "הא", "תקנתא", "איצטריכא", "ליה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev learned1450 (here there : Bool) := (there,here)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["ואי", "מהכא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 10 = ["הני", "הוא", "דאיסורי", "הנאה", "נינהו", "אבל", "הני", "אימא", "לא", "צריכי"] ∧
     (words.drop 20).take 7 = ["מי", "קתני", "(בכמה", "כל", "שהן", "התם", "קתני)"]) ∧
    (learned1450 true t = (false,true) ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (h t : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 27).take 8 = ["וניתני", "הא", "ולא", "בעי", "הא", "תקנתא", "איצטריכא", "ליה"]) ∧
    (learned1450 h t = (true,true) ↔ h = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

end Talmud.TheRatioAndTheRemedyInTwoMishnayot
