import VerifiedTalmud.Catalog
/-! 51a:10–11. Compare only the effect of inability to consummate. Hold every other validity condition fixed. Take the initial inference of validity and the stated obstacle as premises, without assuming the objection stands at the end of the discussion. -/
namespace Talmud.AbayeRavaBetrothalTest
open Catalog

def paragraph10 : List String := ["איתמר", "קידושין", "שאין", "מסורין", "לביאה", "אביי", "אמר", "הוו", "קידושין", "רבא", "אמר", "לא", "הוו", "קידושין", "אמר", "רבא", "בר", "אהינא", "אסברא", "לי", "(דברים", "כד,", "א)", "כי", "יקח", "איש", "אשה", "ובעלה", "קידושין", "המסורין", "לביאה", "הוו", "קידושין", "קידושין", "שאין", "מסורין", "לביאה", "לא", "הוו", "קידושין"]
def paragraph11 : List String := ["תנן", "המקדש", "אשה", "ובתה", "או", "אשה", "ואחותה", "כאחת", "אינן", "מקודשות", "הא", "אחת", "מאשה", "ובתה", "או", "מאשה", "ואחותה", "מקודשת", "ואמאי", "קידושין", "שאין", "מסורין", "לביאה", "נינהו", "תיובתא", "דרבא"]

def words : List String := paragraph10 ++ paragraph11
def survives (p : Person) (possible : Bool) := possible = true ∨ p = «abaye»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 9).take 1 = ["רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["אביי", "אמר", "הוו", "קידושין"] ∧
     (words.drop 9).take 5 = ["רבא", "אמר", "לא", "הוו", "קידושין"]) ∧
    ((survives «abaye» i ↔ survives «rava» i) ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> simp [survives] <;> decide

theorem consequence (p : Person) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 50).take 8 = ["הא", "אחת", "מאשה", "ובתה", "או", "מאשה", "ואחותה", "מקודשת"] ∧
     (words.drop 64).take 2 = ["תיובתא", "דרבא"]) ∧
    ((p = «abaye» ∨ p = «rava») → (¬ survives p false ↔ p = «rava»)) := by
  refine ⟨by decide, ?_⟩
  rintro (rfl | rfl) <;> simp [survives] <;> decide

end Talmud.AbayeRavaBetrothalTest
