import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 9:2:6. The once-daily lightning tradition of Rabbi Yirmeya and Rabbi Zeira is qualified by interruption, with a perfumer analogy.
MODEL: For a nonempty sequence n of flashes let c count inter-flash breaks and b blessings. Treat consecutive flashes without a break as one occasion.
-/
namespace Talmud.LightningEpisodeCount
open Catalog

def test (v w : Person) (n c b : Nat) := v=«rabbi-yirmeyah» ∧ w=«rav-zera» ∧ (c<n ∧ b=c+1)

theorem criterion (n c b : Nat) (q : test «rabbi-yirmeyah» «rav-zera» n c b) :
    b≤n ∧ (n=b ↔ c+1=n) ∧ (b=1 ↔ c=0) := by
  simp [test,«rabbi-yirmeyah»,«rav-zera»] at * <;> grind

theorem boundary (n c b x y z : Nat) (q : test «rabbi-yirmeyah» «rav-zera» n c b) (k : test «rabbi-yirmeyah» «rav-zera» x y z) :
    test «rabbi-yirmeyah» «rav-zera» (n+x) (c+y+1) (b+z) ∧ test «rabbi-yirmeyah» «rav-zera» (n+x) (c+y) (b+z-1) := by
  simp [test,«rabbi-yirmeyah»,«rav-zera»] at * <;> grind

end Talmud.LightningEpisodeCount
