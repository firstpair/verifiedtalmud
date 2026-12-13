import VerifiedTalmud.Catalog
/-! 53b:2. A one-word difference over shaving. -/
namespace Talmud.InsufficientFlesh
open Catalog

def words : List String := ["על", "אבר", "מן", "המת", "ועל", "אבר", "מן", "החי", "שיש", "עליהן", "בשר", "כראוי:", "אין", "עליהן", "בשר", "כראוי", "מאי", "רבי", "יוחנן", "אמר", "אין", "הנזיר", "מגלח", "עליהן", "ריש", "לקיש", "אמר", "הנזיר", "מגלח", "עליהן"]

def clause (p : Person) := if p = «rabbi-yochanan-b-napacha» then (words.drop 20).take 4 else
  if p = «rabbi-shimon-b-lakish» then (words.drop 27).take 3 else []
theorem negation : clause «rabbi-yochanan-b-napacha» = "אין" :: clause «rabbi-shimon-b-lakish» ∧ (clause «rabbi-shimon-b-lakish»).length = 3 := by decide
theorem assignment (p : Person) : (clause p).head? = some "אין" ↔ p = «rabbi-yochanan-b-napacha» := by
  by_cases e : p = «rabbi-yochanan-b-napacha»
  · subst p; decide
  by_cases h : p = «rabbi-shimon-b-lakish»
  · subst p; decide
  simp [clause,e,h]

end Talmud.InsufficientFlesh
