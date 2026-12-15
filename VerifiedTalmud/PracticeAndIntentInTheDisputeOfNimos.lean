import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10b:1. Practice here excludes intent for consumption. Vary the premise that prohibition supplies food intent as explained by the aligned edition. Fix the consumption prohibition and test whether explicit food intent would remove the dependence on the disputed premise. -/
namespace Talmud.PracticeAndIntentInTheDisputeOfNimos
open Catalog

def words : List String := ["הכא", "במאי", "עסקינן", "כגון", "ששחטו", "להתלמד", "בו", "ובפלוגתא", "דנימוס", "ור'", "אליעזר"]

abbrev counts (eatingIntent prohibited substitutes : Bool) := eatingIntent || (prohibited && substitutes)

def inPassage (p : Person) : Bool :=
  if p = «nimos-bekhorot-10b» then decide ((words.drop 8).take 1 = ["דנימוס"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 1 = ["אליעזר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «nimos-bekhorot-10b» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 4 = ["כגון", "ששחטו", "להתלמד", "בו"] ∧
     (words.drop 7).take 4 = ["ובפלוגתא", "דנימוס", "ור'", "אליעזר"]) ∧
    (counts false p true ≠ counts false p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (e : Bool) :
    (inPassage «nimos-bekhorot-10b» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 7 = ["הכא", "במאי", "עסקינן", "כגון", "ששחטו", "להתלמד", "בו"]) ∧
    (counts e true true = counts e true false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.PracticeAndIntentInTheDisputeOfNimos
