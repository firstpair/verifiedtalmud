import VerifiedTalmud.Catalog
/-! 51a:7–8. The first flag marks hair actually cut and buried with the corpse, the second the rule that what stands to be cut is as cut. Ḥizkiyya asks whether that rule applies to uncut hair. He teaches only that cut hair buried with the corpse forms dust that joins; uncut hair is left as a question. -/
namespace Talmud.HairReadyToBeCut
open Catalog

def paragraph7 : List String := ["בעי", "חזקיה", "שערו", "העומד", "לגלח", "צפורן", "העומד", "ליגזז", "מאי", "מי", "אמרינן", "כל", "העומד", "ליגזז", "כגזוז", "דמי", "או", "דלמא", "השתא", "מיהא", "הא", "מחוברין"]
def paragraph8 : List String := ["וניפשוט", "ליה", "מדרבה", "בר", "בר", "חנה", "טעמא", "משום", "דגזז", "הא", "לא", "גזז", "לא", "הכי", "קאמר", "גזז", "הרי", "זה", "גלגלים", "לא", "גזז", "מיבעי", "ליה"]

def words : List String := paragraph7 ++ paragraph8
abbrev joinsDust (cut readyCountsAsCut : Bool) : Bool := cut || readyCountsAsCut

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 0).take 2 = ["בעי", "חזקיה"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 24).take 4 = ["מדרבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 11).take 5 = ["כל", "העומד", "ליגזז", "כגזוז", "דמי"]) ∧
    (joinsDust false true = true ∧ joinsDust false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 37).take 4 = ["גזז", "הרי", "זה", "גלגלים"]) ∧
    (joinsDust true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HairReadyToBeCut
