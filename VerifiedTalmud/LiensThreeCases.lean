import VerifiedTalmud.Catalog
/-! 40b:11. Three changes that displace a lien in Rava’s statement. -/
namespace Talmud.LiensThreeCases
open Catalog

def words : List String := ["כדרבא", "דאמר", "רבא", "הקדש", "חמץ", "ושחרור", "מפקיעין", "מידי", "שיעבוד", "אלא", "מפני", "תיקון", "העולם", "שמא", "ימצאנו", "בשוק"]

def grounds (p : Person) := if p = «rava» then (words.drop 3).take 3 else []
theorem complete (s : String) : s ∈ grounds «rava» ↔ s = "הקדש" ∨ s = "חמץ" ∨ s = "ושחרור" := by
  have e : grounds «rava» = ["הקדש","חמץ","ושחרור"] := by decide
  rw [e]; simp
theorem separate : (grounds «rava»).Nodup ∧ (grounds «rava»).length = 3 ∧
    "תיקון" ∉ grounds «rava» ∧ (words.drop 10).take 3 = ["מפני","תיקון","העולם"] := by decide

end Talmud.LiensThreeCases
