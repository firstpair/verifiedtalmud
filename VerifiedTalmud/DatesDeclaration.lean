import VerifiedTalmud.Catalog
/-! SOURCE Jerusalem Bikkurim 1:3:7. MODELING Read “only” as a necessary condition. Recitation presupposes bringing. No sufficiency claim or application to all fruits. -/
namespace Talmud.DatesDeclaration
open Catalog

def constraints (s : Person) (jericho dried bring recite : Prop) :=
  s = «rabban-shimon-b-gamliel-(ii)» ∧ (bring → jericho) ∧ (recite → dried) ∧ (recite → bring)
theorem necessary (j d b r : Prop) (h : constraints «rabban-shimon-b-gamliel-(ii)» j d b r) (hr : r) :
    j ∧ d := ⟨h.2.1 (h.2.2.2 hr), h.2.2.1 hr⟩
theorem independent (j d : Prop) :
    (∃ b r : Prop, constraints «rabban-shimon-b-gamliel-(ii)» j d b r ∧ b ∧ ¬r) ↔ j := by
  constructor
  · rintro ⟨b,r,h,hb,_⟩
    exact h.2.1 hb
  · exact fun h => ⟨True,False,⟨rfl,fun _ => h,False.elim,False.elim⟩,trivial,id⟩
def exceptionAllowed (p : Person) (bring recite : Prop) := p = «rabbi-shimon-b-elazar» ∧ bring ∧ recite
theorem cannotExtend (b r : Prop) (h : exceptionAllowed «rabbi-shimon-b-elazar» b r) : ¬(¬ b ∧ ¬ r) :=
  fun denied => denied.1 h.2.1

end Talmud.DatesDeclaration
