import VerifiedTalmud.Catalog

namespace Talmud.SupplicationCustom
open Catalog

/- SOURCE: Berakhot 29b:6.
MODELING: Alternative report from Nahman bar Yitzhak limited to the case where the feet have not moved. Treat the two returns as exclusive. -/

def rule (p : Person) (accustomed : Prop) (service : Prop) (start : Prop) := p=«rav-nahman-b-yitzhak» ∧ (accustomed → service) ∧ (¬accustomed → start) ∧ ¬(service ∧ start)

theorem reconstructCustom (accustomed : Prop) (service : Prop) (start : Prop) : rule «rav-nahman-b-yitzhak» accustomed service start → (service ↔ accustomed) ∧ (start ↔ ¬accustomed) := by
  unfold rule at *
  grind

theorem noUniformReturn (accustomed : Prop) (service : Prop) (start : Prop) : rule «rav-nahman-b-yitzhak» accustomed service start → ¬rule «rav-nahman-b-yitzhak» (¬accustomed) service start := by
  unfold rule at *
  grind

end Talmud.SupplicationCustom
