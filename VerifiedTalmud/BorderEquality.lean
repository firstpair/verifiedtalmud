import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 5a:4. Safra son of Rav Yeiva invokes the proverb of two hides costing four each.
MODEL: Follow the English gloss that both parties own adjacent parcels. Compare equal standing with priority by size.
-/
namespace Talmud.BorderEquality
open Catalog

def advantage (speaker : Person) (bySize : Bool) (a b : Nat) :=
  speaker = «rav-safra-b-rav-yeiva» ∧ 0 < a ∧ (b=0 ∨ (bySize ∧ b<a))

theorem discriminates (a b : Nat) :
    (advantage «rav-safra-b-rav-yeiva» true a b ∧
     ¬ advantage «rav-safra-b-rav-yeiva» false a b) ↔ 0 < b ∧ b<a := by
  simp [advantage]; omega

theorem noWinner (a b : Nat) :
    (¬ advantage «rav-safra-b-rav-yeiva» false a b ∧
     ¬ advantage «rav-safra-b-rav-yeiva» false b a) ↔ (0 < a ↔ 0 < b) := by
  simp [advantage]; omega

end Talmud.BorderEquality
