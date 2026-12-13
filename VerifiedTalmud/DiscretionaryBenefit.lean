import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 36b:7-8. Rabbi Yoḥanan assigns the discretionary benefit to one contributing from personal produce for another.
MODEL: Compare donor and owner rules when the beneficiary owns the crop. Use identifiers only, not amounts.
-/
namespace Talmud.DiscretionaryBenefit
open Catalog

def test (v : Person) (donor owner : Nat) := if v=«rabbi-yochanan-b-napacha» then donor else owner

theorem distinction (a b : Nat) :
    test «rabbi-yochanan-b-napacha» a b≠b ↔ a≠b := by
  simp [test] at * <;> omega

theorem impossible :
    ¬∃ rule : Nat → Nat, ∀ a b, rule b=test «rabbi-yochanan-b-napacha» a b := by
  rintro ⟨r,h⟩; have p:=h 1 0; have q:=h 2 0; simp [test] at p q; omega

end Talmud.DiscretionaryBenefit
