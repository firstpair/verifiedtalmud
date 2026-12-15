import VerifiedTalmud.Catalog
/-! 4a:5. Treat the latter rendering as a claim that each disputant shares Rav’s position on the issue in question. Compare any two participants on this issue. No agreement on other issues is assumed. -/
namespace Talmud.RavAndTheClaimOfAgreement
open Catalog

def words : List String := ["ורב", "דאמר", "כדברי", "הכל"]

abbrev agreesWithAll (view : Person → Prop) (panel : Person → Prop) := ∀ p, panel p → (view p ↔ view «rav»)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  false

theorem textualCase (view panel : Person → Prop) (p : Person) (hp : panel p) (h : agreesWithAll view panel) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 2 = ["ורב", "דאמר"]) ∧
    (view p ↔ view «rav») := by
  refine ⟨by decide, ?_⟩
  exact h p hp

theorem consequence (view panel : Person → Prop) (p q : Person) (hp : panel p) (hq : panel q) (h : agreesWithAll view panel) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 2 = ["כדברי", "הכל"]) ∧
    (view p ↔ view q) := by
  refine ⟨by decide, ?_⟩
  exact (h p hp).trans (h q hq).symm

end Talmud.RavAndTheClaimOfAgreement
