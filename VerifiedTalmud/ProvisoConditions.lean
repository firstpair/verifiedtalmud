import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 7:1:5. Yannai requires recollection. Simeon bar Abba transmits Yohanan's requirement of whispering. Zeira answers a separate objection by the earlier proviso.
MODEL: Compare necessary conditions, not rival full rulings.
-/
namespace Talmud.ProvisoConditions
open Catalog

def test (v : Person) (prior recalled spoken : Prop) :=
  prior ∧ (if v = «rabbi-yannai» then recalled else spoken)

theorem common (p r s : Prop) :
    (test «rabbi-yannai» p r s ∧ test «rabbi-yochanan-b-napacha» p r s) ↔
      p ∧ r ∧ s := by
  simp [test, «rabbi-yannai», «rabbi-yochanan-b-napacha»]; grind

theorem diagnostic (p r s : Prop) :
    (test «rabbi-yannai» p r s ↔ test «rabbi-yochanan-b-napacha» p r s) ↔
      (p → (r ↔ s)) := by
  simp [test, «rabbi-yannai», «rabbi-yochanan-b-napacha»]

theorem noSubstitution :
    ¬ ∀ r s, test «rabbi-yannai» True r s → test «rabbi-yochanan-b-napacha» True r s := by
  intro h
  have k := h True False
  simp [test, «rabbi-yannai», «rabbi-yochanan-b-napacha»] at k

end Talmud.ProvisoConditions
