import VerifiedTalmud.Catalog

namespace Talmud.ReportedPractice
open Catalog

/- SOURCE: Jerusalem Niddah 3:1:1–3. Johanan's qualification to
Judah's statement, Zeira's distinction between observing practice
and declaring a ruling, and Johanan's report from Shimon.
MODELING: The color comparison is confined to absence of accompanying
blood. Compare grounds for classification, without biological claims. -/

def qualified (via source : Person) (color : Prop) :=
  via = «rabbi-yochanan-b-napacha» ∧ source = «rabbi-yehudah-b-ilai» ∧ color

def internal (via source : Person) (collected : Prop) :=
  via = «rabbi-yochanan-b-napacha» ∧ source = «shimon-bar-yochai» ∧ collected

theorem disagreement (color found : Prop) :
    (¬ (qualified «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» color ↔
        internal «rabbi-yochanan-b-napacha» «shimon-bar-yochai» found)) ↔
    ((color ∧ ¬ found) ∨ (found ∧ ¬ color)) := by
  unfold qualified internal
  grind

theorem noAutomaticTransfer :
    ¬ ∃ infer : Prop → Prop, ∀ color found,
      infer (qualified «rabbi-yochanan-b-napacha» «rabbi-yehudah-b-ilai» color) ↔
        internal «rabbi-yochanan-b-napacha» «shimon-bar-yochai» found := by
  rintro ⟨f,h⟩
  exact ((h True False).mp ((h True True).mpr ⟨rfl,rfl,trivial⟩)).2.2

structure Evidence where
  seen : Prop
  pronounced : Prop
  accepted : Prop

def correction (critic subject : Person) (e : Evidence) :=
  critic = «rav-zera» ∧ subject = «shmuel-(amora)» ∧ e.seen ∧ ¬ e.pronounced

theorem acceptanceOpen (a : Prop) :
    ∃ e, correction «rav-zera» «shmuel-(amora)» e ∧ (e.accepted ↔ a) := by
  exact ⟨⟨True,False,a⟩,⟨rfl,rfl,trivial,id⟩,Iff.rfl⟩

theorem unsupportedBridge (e : Evidence) (h : correction «rav-zera» «shmuel-(amora)» e) :
    ¬ (e.seen → e.pronounced) ∧ (¬ (e.accepted → e.pronounced) ↔ e.accepted) := by
  unfold correction at h
  grind

end Talmud.ReportedPractice
