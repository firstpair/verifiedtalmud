import VerifiedTalmud.Catalog
/-! 14a:6-7. Restrict the comparison to two distinct courts in one city that may issue different rulings. -/
namespace Talmud.TwoCityCourts
open Catalog

def faction (p : Person) (a b : Bool) : Bool := p = «abaye» && a != b


theorem boundary (a b : Bool) :
    faction «abaye» a b ≠ faction «rava» a b ↔ a ≠ b := by cases a <;> cases b <;> decide

theorem coalition (a b c : Bool) (ab : faction «abaye» a b = false) (bc : faction «abaye» b c = false) :
    faction «abaye» a c = false := by simp [faction] at *; exact ab.trans bc

end Talmud.TwoCityCourts
