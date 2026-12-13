import VerifiedTalmud.Catalog
/-! 43a:2. The disputed liability for the log of oil. -/
namespace Talmud.OilPigulDispute
open Catalog

def words : List String := ["לוג", "שמן", "של", "מצורע", "ר'", "שמעון", "אומר", "אין", "חייבין", "עליו", "משום", "פיגול", "ורבי", "מאיר", "אומר", "חייבין", "עליו", "משום", "פיגול", "שדם", "האשם", "מתירו", "וכל", "שיש", "לו", "מתירין", "בין", "לאדם", "בין", "למזבח", "חייבין", "עליו", "משום", "פיגול"]

def clause (p : Person) := if p = «shimon-bar-yochai» then (words.drop 7).take 5 else
  if p = «rabbi-meir» then (words.drop 15).take 4 else []
theorem negation : clause «shimon-bar-yochai» = "אין" :: clause «rabbi-meir» ∧ (clause «rabbi-meir»).length = 4 := by decide
theorem assignment (p : Person) : (clause p).head? = some "אין" ↔ p = «shimon-bar-yochai» := by
  by_cases e : p = «shimon-bar-yochai»
  · subst p; decide
  by_cases h : p = «rabbi-meir»
  · subst p; decide
  simp [clause,e,h]

end Talmud.OilPigulDispute
