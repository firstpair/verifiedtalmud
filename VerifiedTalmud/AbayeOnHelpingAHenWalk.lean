import VerifiedTalmud.Catalog
/-! 128b:9. The hen lifts itself while supported, so the edition describes actual carrying. The model isolates this mechanism. With support fixed, the difference is whether the hen raises itself off the ground. Other Shabbat restrictions are outside this test. -/
namespace Talmud.AbayeOnHelpingAHenWalk
open Catalog

def words : List String := ["תרנגולת", "מאי", "טעמא", "לא", "אמר", "אביי", "משום", "דמקפיא", "נפשה"]

abbrev carried (supported liftsItself : Bool) := supported && liftsItself

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["תרנגולת", "מאי", "טעמא", "לא", "אמר", "אביי"]) ∧
    (carried true true = true ∧ carried true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 3 = ["משום", "דמקפיא", "נפשה"]) ∧
    (carried true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AbayeOnHelpingAHenWalk
