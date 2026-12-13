import VerifiedTalmud.Catalog

namespace Talmud.ProvincialDowry
open Catalog

/- SOURCE: Ketubot 67a:11–12.
MODELING: Abaye identifies fifty provincial dinars. Use the English witness’s conversion of eight provincial units per standard dinar. Model only the minimum, without a top-up for individual dignity. -/

def minimum (reading : Option Person) (n : Nat) :=
  if reading=some abaye then 50*n else 400*n

theorem difference (n b : Nat) : (minimum (some abaye) n ≤ b ∧ b < minimum none n) ↔ 50*n≤b ∧ b<400*n := by
  simp [minimum]

theorem coins (n : Nat) : minimum (some abaye) 1 ≤ 8*n ↔ 7≤n := by
  simp [minimum] <;> omega

theorem pool (n : Nat) : minimum (some abaye) 2 ≤ 8*n ↔ 13≤n := by
  simp [minimum] <;> omega

end Talmud.ProvincialDowry
