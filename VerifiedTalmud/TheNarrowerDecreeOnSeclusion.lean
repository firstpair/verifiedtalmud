import VerifiedTalmud.Catalog
/-! 21b:3. The aligned discussion connects Rav’s report of a decree in David’s time to Amnon and Tamar. Treat prior Torah prohibitions as an input. The addition requires both seclusion and unmarried status. The correction combines the two expressions in 21b:1 into one case. Test what this decree adds, without evaluating other rules. -/
namespace Talmud.TheNarrowerDecreeOnSeclusion
open Catalog

def words : List String := ["אלא", "אימא", "גזרו", "על", "ייחוד", "דפנויה"]

abbrev covered1587 (prior single alone : Bool) := prior || (single && alone)
def inPassage (p : Person) : Bool := [«rav»,«king-david»,«amnon»,«tamar-(absalom)»].contains p

theorem textualCase (p s a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «king-david» = true ∧
     inPassage «amnon» = true ∧
     inPassage «tamar-(absalom)» = true ∧
     (words.drop 0).take 6 = ["אלא", "אימא", "גזרו", "על", "ייחוד", "דפנויה"]) ∧
    (covered1587 p s a ≠ p ↔ p = false ∧ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> cases a <;> decide

theorem consequence (p s a : Bool) :
    (inPassage «rav» = true ∧
     inPassage «king-david» = true ∧
     inPassage «amnon» = true ∧
     inPassage «tamar-(absalom)» = true ∧
     (words.drop 2).take 4 = ["גזרו", "על", "ייחוד", "דפנויה"]) ∧
    (covered1587 p false a = p ∧ covered1587 p s false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> cases a <;> decide

end Talmud.TheNarrowerDecreeOnSeclusion
