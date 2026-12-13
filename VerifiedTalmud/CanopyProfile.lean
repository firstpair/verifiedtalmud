import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 102a:18-19. Rav Sheshet son of Rav Idi excludes a handbreadth at the top or anywhere less than three from it.
MODEL: Widths in hundredths of a handbreadth, depths in tenths. Model only these initial necessary tests, before later qualifications. Width is an arbitrary function of depth.
-/
namespace Talmud.CanopyProfile
open Catalog

def passes (v : Person) (w : Nat → Nat) :=
  v=«rav-sheshet-b-rav-idi» ∧ ∀ d, d<30 → w d<100

theorem linear (a b : Nat) :
    passes «rav-sheshet-b-rav-idi» (fun d => a+b*d) ↔ a+29*b<100 := by
  constructor
  · intro h; have k:=h.2 29 (by decide); simp at k; omega
  · intro h; refine ⟨rfl,?_⟩; intro d hd; dsimp; have he:=Nat.mul_le_mul_left b (show d≤29 by omega); omega

theorem edge (s : Nat) :
    passes «rav-sheshet-b-rav-idi» (fun d => if d<s then 99 else 100) ↔ 30≤s := by
  constructor
  · intro h; by_cases k : s<30
    · have e:=h.2 s k; simp at e
    · omega
  · intro h; refine ⟨rfl,?_⟩; intro d hd; simp [show d<s by omega]

end Talmud.CanopyProfile
