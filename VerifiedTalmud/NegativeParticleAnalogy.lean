import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 6:1:19. Rabbi Hiyya notes the same negative particle in both verses and Rabbi Yose son of Rabbi Bun reports that the two traditions remain distinct.
MODEL: Treat the operative textual feature as identical. Compare two proposed outcomes only under a hypothesis of dependence on that feature alone. No sanction is decided.
-/
namespace Talmud.NegativeParticleAnalogy
open Catalog

def test (v w : Person) (u x y : Prop) := v=«rabbi-chiyya» ∧ w=«rebbi-yose-b-rebbu-abun» ∧ (u → (x ↔ y))

theorem criterion (u x y : Prop) (h : test «rabbi-chiyya» «rebbi-yose-b-rebbu-abun» u x y) (q : ¬(x ↔ y)) :
    ¬u ∧ test «rabbi-chiyya» «rebbi-yose-b-rebbu-abun» u (¬x) y := by
  simp [test,«rabbi-chiyya»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

theorem boundary (x y : Prop) :
    (test «rabbi-chiyya» «rebbi-yose-b-rebbu-abun» True x y ∨ test «rabbi-chiyya» «rebbi-yose-b-rebbu-abun» True x (¬y)) ∧ ¬(test «rabbi-chiyya» «rebbi-yose-b-rebbu-abun» True x y ∧ test «rabbi-chiyya» «rebbi-yose-b-rebbu-abun» True x (¬y)) := by
  simp [test,«rabbi-chiyya»,«rebbi-yose-b-rebbu-abun»] at * <;> grind

end Talmud.NegativeParticleAnalogy
