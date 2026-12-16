import VerifiedTalmud.Catalog
/-! 85a:3. Use the comparable person’s requested compensation as the pain component. Additivity is a modeling assumption. For any positive total, attributing either all or none to damage leaves different residuals. The question leaves the actual appraisal method open. -/
namespace Talmud.SeparatingPainFromDamage
open Catalog

def words : List String := ["אומדין", "כמה", "אדם", "כיוצא", "בזה", "רוצה", "ליטול", "וכו':", "צער", "במקום", "נזק", "היכי", "שיימינן"]

abbrev balance386 (combined damage : Nat) := combined - damage

theorem textualCase (d p : Nat) :
    ((words.drop 0).take 7 = ["אומדין", "כמה", "אדם", "כיוצא", "בזה", "רוצה", "ליטול"]) ∧
    (balance386 (d+p) d = p) := by
  refine ⟨by decide, ?_⟩
  unfold balance386
  omega

theorem consequence (n : Nat) :
    ((words.drop 8).take 5 = ["צער", "במקום", "נזק", "היכי", "שיימינן"]) ∧
    (0 < n → balance386 n 0 ≠ balance386 n n) := by
  refine ⟨by decide, ?_⟩
  unfold balance386
  omega

end Talmud.SeparatingPainFromDamage
