import VerifiedTalmud.Catalog

namespace Talmud.CheeseObjection
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 2:7:1–8.
MODELING: Distinguish forbidding consumption, forbidding benefit, and incurring liability for misuse. Model only arguments made about these links. The dirty-cup reply concerns the cited precedent, not the curdling practice. -/

def challenge (via questioner respondent : Person) (cause benefitBan : Prop) :=
  via = «rabbi-yehudah-b-ilai» ∧ questioner = «rabbi-yishmael-b-elisha» ∧
  respondent = «rabbi-yehoshua-b-hananyah» ∧ (cause → benefitBan) ∧ ¬ benefitBan

theorem excluded (a b : Prop)
    (h : challenge «rabbi-yehudah-b-ilai» «rabbi-yishmael-b-elisha» «rabbi-yehoshua-b-hananyah» a b) :
    ¬ a := by
  exact fun ha => h.2.2.2.2 (h.2.2.2.1 ha)

def precedent (p : Person) (consumed benefit misuse : Prop) :=
  p = «rabbi-shimon-b-lakish» ∧ consumed ∧ ¬ benefit ∧ ¬ misuse

theorem cannotInfer (c b m : Prop) (h : precedent «rabbi-shimon-b-lakish» c b m) :
    ¬ (c → b) ∧ ¬ (c → m) ∧ (b → m) := by
  exact ⟨fun k => h.2.2.1 (k h.2.1),fun k => h.2.2.2 (k h.2.1),
    fun x => (h.2.2.1 x).elim⟩

theorem noUniversalRule :
    ¬ ∃ f : Prop → Prop, (∀ c b m, precedent «rabbi-shimon-b-lakish» c b m → (f c ↔ b)) ∧
      (∀ c : Prop, c → f c) := by
  rintro ⟨f,h,k⟩
  exact (h True False False ⟨rfl,trivial,id,id⟩).mp (k True trivial)

end Talmud.CheeseObjection
