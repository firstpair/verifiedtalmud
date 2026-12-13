import VerifiedTalmud.Catalog
/-! 25b:8–9. ARGUMENT The three-member teaching is the premise of the objection to a lone adjudicator. -/
namespace Talmud.PanelSize
open Catalog

def panel (via source : Person) (others : Nat) :=
  via = «rav-hiyya-b-avin» ∧ source = «rav-amram» ∧ 1 + others = 3

theorem colleagues (n : Nat) : panel «rav-hiyya-b-avin» «rav-amram» n ↔ n = 2 := by simp [panel]; omega

theorem solo : ¬panel «rav-hiyya-b-avin» «rav-amram» 0 ∧ ¬panel «rav-hiyya-b-avin» «rav-amram» 1 := by unfold panel; decide

end Talmud.PanelSize
