import VerifiedTalmud.Catalog

namespace Talmud.SeasonalBath
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 2:3:10–11.
MODELING: Continuing designation across seasonal inactivity, without deciding the effect of permanent conversion. The adjacent report distinguishes transmitting a ruling from relying on it. The uncertain word פיליוס is deliberately left uninterpreted. -/

def seasonal (asker respondent : Person) (active status : Nat → Prop) :=
  asker = «rabbi-yirmeyah» ∧ respondent = «rav-zera» ∧
  (∃ summer winter, active summer ∧ ¬ active winter) ∧ ∀ time, status time

theorem inactive {a s} (h : seasonal «rabbi-yirmeyah» «rav-zera» a s) :
    ∃ time, s time ∧ ¬ a time := by
  obtain ⟨_,w,_,off⟩ := h.2.2.1
  exact ⟨w,h.2.2.2 w,off⟩

theorem statusDoesNotDetermineUse {a s} (h : seasonal «rabbi-yirmeyah» «rav-zera» a s) :
    ¬ ∃ predict : Prop → Prop, ∀ t, predict (s t) ↔ a t := by
  obtain ⟨u,w,on,off⟩ := h.2.2.1
  have same : s u = s w := propext ⟨fun _ => h.2.2.2 w,fun _ => h.2.2.2 u⟩
  rintro ⟨f,k⟩
  have e := (k u).mpr on
  rw [same] at e
  exact off ((k w).mp e)

def testimony (via teacher : Person) (transmitted relied : Prop) :=
  via = «rebbi-ammi-the-physician» ∧ teacher = «rabbi-yirmeyah» ∧ transmitted ∧ ¬ relied

theorem reliance {t r : Prop} (h : testimony «rebbi-ammi-the-physician» «rabbi-yirmeyah» t r) :
    ¬ (t → r) ∧ ¬ (¬ r → ¬ t) := by
  exact ⟨fun e => h.2.2.2 (e h.2.2.1),fun e => e h.2.2.2 h.2.2.1⟩

end Talmud.SeasonalBath
