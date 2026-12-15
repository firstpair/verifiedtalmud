import VerifiedTalmud.Catalog
/-! 24a:9. Assume the witnesses are formally established as conspiring. Isolate the ground for reverting to ordinary status supplied in this paragraph. Treat the jealousy offering as the source case, independently of accepting the comparison. -/
namespace Talmud.TheOfferingAfterTheWitnessesAreDiscredited
open Catalog

def words : List String := ["בפלוגתא", "אשם", "תלוי", "שהוזמו", "עדיו", "רבי", "אלעזר", "אומר", "הרי", "היא", "כמנחת", "קנאות", "דתניא", "נמצאו", "עדיה", "זוממין", "מנחתה", "תצא", "לחולין"]

inductive Offering where | provisional | jealousy deriving DecidableEq
abbrev ordinary (extend discredited : Bool) (k : Offering) := discredited = true ∧ (k = .jealousy ∨ extend = true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (k : Offering) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 1).take 4 = ["אשם", "תלוי", "שהוזמו", "עדיו"] ∧
     (words.drop 8).take 4 = ["הרי", "היא", "כמנחת", "קנאות"]) ∧
    ((ordinary true true k ∧ ¬ ordinary false true k) ↔ k = .provisional) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 6 = ["נמצאו", "עדיה", "זוממין", "מנחתה", "תצא", "לחולין"]) ∧
    (ordinary e true .jealousy) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheOfferingAfterTheWitnessesAreDiscredited
