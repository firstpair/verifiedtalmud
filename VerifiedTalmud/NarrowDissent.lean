import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 10:4:2. Rabbi Yirmeya allows retention after ḥalitza. Rabbi Yoḥanan requires departure. The cited dissent denies an offspring consequence only.
MODEL: Treat continued departure as the passage’s reading of the limited dissent, not a logical consequence of its bare wording.
-/
namespace Talmud.NarrowDissent
open Catalog

def test (v : Person) (released remains : Prop) := (v=«rabbi-yirmeyah» ∧ released ∧ remains) ∨ (v=«rabbi-yochanan-b-napacha» ∧ ¬remains)

theorem opposition (r : Prop) :
    (∀ x, test «rabbi-yirmeyah» r x ↔ ¬test «rabbi-yochanan-b-napacha» r x) ↔ r := by
  constructor
  · intro h; have u:=h True; simpa [test,«rabbi-yirmeyah»,«rabbi-yochanan-b-napacha»] using u
  · intro h x; simp [test,«rabbi-yirmeyah»,«rabbi-yochanan-b-napacha»,h]

theorem insufficient :
    ¬∃ f : Prop → Prop, (test «rabbi-yirmeyah» True (f False) ∧ test «rabbi-yochanan-b-napacha» True (f False)) := by
  rintro ⟨f,h,k⟩; simp [test,«rabbi-yirmeyah»,«rabbi-yochanan-b-napacha»] at h k; contradiction

end Talmud.NarrowDissent
