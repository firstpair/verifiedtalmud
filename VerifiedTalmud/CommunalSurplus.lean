import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 12b:2. Nahman bar Isaac defends Nahman bar Hisda's exclusion by quoting Shimi of Nehardea.
MODEL: Test the two premises needed for the exclusion, varying whether the offering is a supplement, communal, or a bird.
-/
namespace Talmud.CommunalSurplus
open Catalog

def argument (v : Person) (supplement communal bird : Prop) :=
  v = «rav-nahman-b-yitzhak» ∧ (supplement → communal) ∧ (communal → ¬ bird)

def conclusion (v : Person) (supplement bird : Prop) :=
  v = «rav-nahman-b-hisda» ∧ (supplement → ¬ bird)

theorem elimination (s b : Prop) :
    (∃ c, argument «rav-nahman-b-yitzhak» s c b) ↔
      conclusion «rav-nahman-b-hisda» s b := by
  constructor
  · rintro ⟨c,_,a,d⟩; exact ⟨rfl,fun h => d (a h)⟩
  · intro h; exact ⟨s,rfl,id,h.2⟩

theorem necessary :
    (∃ c : Prop, (True → c) ∧ ¬ conclusion «rav-nahman-b-hisda» True True) ∧
    (∃ c : Prop, (c → ¬ True) ∧ ¬ conclusion «rav-nahman-b-hisda» True True) := by
  exact ⟨⟨True,id,by simp [conclusion]⟩,⟨False,by simp [conclusion]⟩⟩

end Talmud.CommunalSurplus
