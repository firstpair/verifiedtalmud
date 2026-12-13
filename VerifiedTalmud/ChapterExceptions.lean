import VerifiedTalmud.Catalog

namespace Talmud.ChapterExceptions
open Catalog

/- SOURCE: Shabbat 67a:17–18.
MODELING: Classify customs in the specified chapter under the stated exceptions. Assume the exceptions form a subset. No medical efficacy is claimed. -/

def account (listed : Nat) (excepted : Nat) (classified : Nat) := excepted≤listed ∧ classified+excepted=listed

theorem incompleteUniversal (listed : Nat) (excepted : Nat) (classified : Nat) : account listed excepted classified → (classified=listed ↔ excepted=0) := by
  unfold account at *
  grind

theorem effectOfEnlargingTheException (listed : Nat) (excepted : Nat) (classified : Nat) : account listed excepted classified → ∀ k : Nat, account listed (excepted+1) k → classified=k+1 := by
  unfold account at *
  grind

end Talmud.ChapterExceptions
