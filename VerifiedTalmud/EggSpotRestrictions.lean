import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 10:6:10-11. Rabbi Yoḥanan’s report includes both white and yolk. Rabbi Ḥalafta son of Shaul distinguishes them. Rabbi Zeira further locates the restriction in the yolk.
MODEL: Compare the unqualified two-part statements with the site qualification as a further reading. Keep a blood spot present throughout.
-/
namespace Talmud.EggSpotRestrictions
open Catalog

def test (v : Person) (yolk site : Prop) := v=«rabbi-yochanan-b-napacha» ∨ (v=«rebbi-halaphta-b-shal» ∧ yolk) ∨ (v=«rav-zera» ∧ yolk ∧ site)

theorem criterion (y s : Prop) :
    (test «rabbi-yochanan-b-napacha» y s ∧ ¬test «rebbi-halaphta-b-shal» y s) ∨ (test «rebbi-halaphta-b-shal» y s ∧ ¬test «rav-zera» y s) ↔ ¬y ∨ ¬s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rebbi-halaphta-b-shal»,«rav-zera»] at * <;> grind

theorem boundary (y s : Prop) (h : test «rabbi-yochanan-b-napacha» y s ∧ ¬test «rav-zera» y s) :
    (test «rebbi-halaphta-b-shal» y s → y ∧ ¬s) ∧ (¬test «rebbi-halaphta-b-shal» y s → ¬y) := by
  simp [test,«rabbi-yochanan-b-napacha»,«rebbi-halaphta-b-shal»,«rav-zera»] at * <;> grind

end Talmud.EggSpotRestrictions
