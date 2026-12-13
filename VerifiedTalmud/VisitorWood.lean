import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 82a:3. Rav Pappa's visitor distinction against Hama bar Ukva (82a:2), defended by Zevid (82a:4).
MODEL: Restrict to a visitor without local wood and the small remnant.
-/
namespace Talmud.VisitorWood
open Catalog

def allowed (v : Person) (departed : Prop) :=
  v = «rebbi-hamai-b-uqba» ∨ v = «rav-zevid» ∨ departed

theorem travel (d : Prop) :
    (allowed «rebbi-hamai-b-uqba» d ↔ allowed «rav-pappa» d) ↔ d := by
  simp [allowed, «rebbi-hamai-b-uqba», «rav-pappa», «rav-zevid»]

theorem diagnostic (d : Prop) :
    (allowed «rav-zevid» d ∧ ¬ allowed «rav-pappa» d) ↔ ¬ d := by
  simp [allowed, «rebbi-hamai-b-uqba», «rav-pappa», «rav-zevid»]

end Talmud.VisitorWood
