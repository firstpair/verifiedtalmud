import VerifiedTalmud.Catalog

/-!
SOURCE: Zevachim 97a:3. Ahadvoi bar Ami objects to treating all festival days as one. Natan limits Tarfon's statement at 97a:4.
MODEL: Count day transitions only. Assume the ordinary consumption limit has a last permitted day in the festival.
-/
namespace Talmud.FestivalCollapse
open Catalog

def late (v : Person) (merged : Bool) (limit day : Nat) :=
  v = «rav-achadvoi-b-ami» ∧ limit < (if merged then 0 else day)

theorem counterexample (last n : Nat) :
    (∃ day, day ≤ n ∧ late «rav-achadvoi-b-ami» false last day ∧
      ¬ late «rav-achadvoi-b-ami» true last day) ↔ last < n := by
  simp [late]
  constructor
  · rintro ⟨d,h,k⟩; omega
  · intro h; exact ⟨n, by omega, h⟩

theorem loss (d n : Nat) :
    ¬ late «rav-achadvoi-b-ami» true n d ∧
    (late «rav-achadvoi-b-ami» false n d → late «rav-achadvoi-b-ami» false n (d+1)) := by
  simp [late]; omega

end Talmud.FestivalCollapse
