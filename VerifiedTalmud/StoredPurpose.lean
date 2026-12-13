import VerifiedTalmud.Catalog

namespace Talmud.StoredPurpose
open Catalog

/- SOURCE: Shabbat 90b:7–8.
MODELING: Abaye preserves the original storage purpose despite forgetting it. Contrast any positive amount with the ordinary carrying threshold. -/

def storedPurpose (p : Person) (amount : Nat) (ordinary : Nat) := p=abaye ∧ (0<amount ∧ amount<ordinary)

theorem criterion (amount : Nat) (ordinary : Nat) (h : storedPurpose abaye amount ordinary) : ¬storedPurpose abaye (amount+1) ordinary ↔ amount+1=ordinary := by
  unfold storedPurpose at *
  grind

theorem consequence (amount : Nat) (ordinary : Nat) (b : Nat) (h : storedPurpose abaye amount ordinary) (k : storedPurpose abaye (amount+b) ordinary) : b<ordinary ∧ b<ordinary-amount := by
  unfold storedPurpose at *
  grind

end Talmud.StoredPurpose
