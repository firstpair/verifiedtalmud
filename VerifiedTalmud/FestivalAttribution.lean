import VerifiedTalmud.Catalog

namespace Talmud.FestivalAttribution
open Catalog
set_option autoImplicit false

def covers (reporter view : Person) :=
  reporter = «shmuel-(amora)» ∨ (reporter = «rav-chisda» ∧ view = «rabbi-yehudah-b-ilai»)

theorem agreement (v : Person) :
    (covers «shmuel-(amora)» v ↔ covers «rav-chisda» v) ↔ v = «rabbi-yehudah-b-ilai» := by
  simp [covers, show «rav-chisda» ≠ «shmuel-(amora)» by decide]

theorem sample (views : Person → Prop) :
    (∀ v, views v → (covers «shmuel-(amora)» v ↔ covers «rav-chisda» v)) ↔
    (∀ v, views v → v = «rabbi-yehudah-b-ilai») := by
  simp only [agreement]

end Talmud.FestivalAttribution
