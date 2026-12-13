import VerifiedTalmud.Catalog
/-! 74a:7. Model when a tannaitic dispute remains, separately from deciding whose view prevails. -/
namespace Talmud.LiveLimbDispute
open Catalog

def disputed (p : Person) (live : Bool) := p = «rabbah-b-nachmani» || (p = «rav-chisda» && live)


theorem scope (live : Bool) :
    disputed «rav-chisda» live = disputed «rabbah-b-nachmani» live ↔ live = true := by cases live <;> decide

theorem separating (a b : Bool) :
    disputed «rav-chisda» a ≠ disputed «rav-chisda» b ↔ a ≠ b ∧ disputed «rabbah-b-nachmani» a = disputed «rabbah-b-nachmani» b := by cases a <;> cases b <;> decide

end Talmud.LiveLimbDispute
