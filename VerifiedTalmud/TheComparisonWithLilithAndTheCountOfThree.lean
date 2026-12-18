import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 100b:26–27. Count the hair comparison with Lilith, seated posture and serving as a pillow separately. Lilith is the figure in a simile. Use the subtotal from 100b:24. The other view classifies all three as praise and supplies a different list. Count only the contribution of this baraita. -/
namespace Talmud.TheComparisonWithLilithAndTheCountOfThree
open Catalog

def paragraph26 : List String := ["במתניתא", "תנא", "מגדלת", "שער", "כלילית", "ויושבת", "ומשתנת", "מים", "כבהמה", "ונעשית", "כר", "לבעלה"]
def paragraph27 : List String := ["ואידך", "הני", "שבח", "הוא", "לה"]

def words : List String := paragraph26 ++ paragraph27
abbrev additions1515 (hair seated pillow : Bool) : Nat := hair.toNat + seated.toNat + pillow.toNat
abbrev tally1515 (praise : Bool) := 7 + if praise then 0 else additions1515 true true true

def inPassage (p : Person) : Bool :=
  if p = «lilith» then decide ((words.drop 4).take 1 = ["כלילית"]) else
  false

theorem textualCase (h s p : Bool) :
    (inPassage «lilith» = true ∧
     (words.drop 2).take 3 = ["מגדלת", "שער", "כלילית"] ∧
     (words.drop 5).take 7 = ["ויושבת", "ומשתנת", "מים", "כבהמה", "ונעשית", "כר", "לבעלה"]) ∧
    (additions1515 h s p = 3 ↔ h = true ∧ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «lilith» = true ∧
     (words.drop 2).take 3 = ["מגדלת", "שער", "כלילית"] ∧
     (words.drop 12).take 5 = ["ואידך", "הני", "שבח", "הוא", "לה"]) ∧
    (tally1515 p = 10 ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheComparisonWithLilithAndTheCountOfThree
