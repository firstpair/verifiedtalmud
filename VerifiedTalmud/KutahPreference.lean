import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 145b:8. Johanan's reaction and Rav Gaza's report of requests for Babylonian kutah.
MODEL: distinguish reported requests from inferred preferences. The inference that not everyone disliked it requires a nonempty sample and a link between requesting and liking it.
-/
namespace Talmud.KutahPreference
open Catalog

def report (v : Person) (group requests : Person → Prop) :=
  v = «rav-gaza» ∧ ∀ p, group p → requests p

def aversion (who : Person) (dislikes : Person → Prop) :=
  who = «rabbi-yochanan-b-napacha» ∧ dislikes who

theorem contrast (group asks dislikes : Person → Prop)
    (r : report «rav-gaza» group asks)
    (j : aversion «rabbi-yochanan-b-napacha» dislikes)
    (somebody : ∃ p, group p) (bridge : ∀ p, asks p → ¬dislikes p) :
    ∃ p, group p ∧ ¬dislikes p ∧ p ≠ «rabbi-yochanan-b-napacha» := by
  obtain ⟨p,h⟩ := somebody
  have k := bridge p (r.2 p h)
  exact ⟨p,h,k,fun e => k (e.symm ▸ j.2)⟩

theorem missingBridge (group : Person → Prop) :
    ∃ asks dislikes, report «rav-gaza» group asks ∧
      aversion «rabbi-yochanan-b-napacha» dislikes ∧ ∀ p, dislikes p := by
  exact ⟨fun _ => True,fun _ => True,⟨rfl,fun _ _ => trivial⟩,⟨rfl,trivial⟩,fun _ => trivial⟩

theorem emptySample (g : Person → Prop) :
    report «rav-gaza» g (fun _ => False) ↔ ¬∃ p, g p := by
  simp [report]

end Talmud.KutahPreference
