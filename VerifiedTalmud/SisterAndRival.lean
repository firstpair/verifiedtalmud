import VerifiedTalmud.Catalog
/-! 8b:6. In Rava’s report, distinguish the forbidden relation from her co-wife. The flag indicates the levirate context. -/
namespace Talmud.SisterAndRival
open Catalog

def barred (p : Person) (levirate rival : Bool) := p = «rava» && (levirate || !rival)


theorem wives (lev : Bool) :
    (barred «rava» lev false = barred «rava» lev true) ↔ lev = true := by cases lev <;> decide

theorem context (r : Bool) :
    (barred «rava» false r ≠ barred «rava» true r) ↔ r = true := by cases r <;> decide

end Talmud.SisterAndRival
