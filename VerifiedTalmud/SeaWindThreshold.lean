import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 23a:4. Abaye locates the disagreement between ordinary land and sea wind. The gloss equates ordinary sea and exceptional land wind.
MODEL: Resistance and wind requirements on one ordered scale, all other requirements met.
-/
namespace Talmud.SeaWindThreshold
open Catalog

def stands (v : Person) (strength land sea : Nat) :=
  if v=«rabbi-akiva» then land ≤ strength else v=«rabban-gamliel» ∧ sea ≤ strength

theorem isolate (x l s : Nat) :
    stands «rabbi-akiva» x l s ∧ ¬stands «rabban-gamliel» x l s ↔ l≤x ∧ x<s := by
  simp [stands,«rabban-gamliel»,«rabbi-akiva»]

theorem existence (l s : Nat) :
    (∃ x, stands «rabbi-akiva» x l s ∧ ¬ stands «rabban-gamliel» x l s) ↔ l<s := by
  simp only [isolate]
  exact ⟨fun ⟨_,a,b⟩ => by omega,fun h => ⟨l,by omega,h⟩⟩

theorem insufficientEvidence (l s w : Nat) (h : 0<l) (k : l<s) (p : s<w) :
    ∃ a b, a<w ∧ b<w ∧ ¬ stands «rabbi-akiva» a l s ∧ stands «rabban-gamliel» b l s := by
  refine ⟨0,s,by omega,p,?_,?_⟩ <;> simp [stands,«rabban-gamliel»,«rabbi-akiva»] <;> omega

end Talmud.SeaWindThreshold
