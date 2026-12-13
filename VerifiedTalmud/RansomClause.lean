import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:10:2. Hiyya bar Aha supports Rav by the clause about restoration as wife.
MODEL: Test the ordinary marriage clause only, after death when heirs are asked to pay. Hiyya's argument uses restoration as a necessary condition. No extension to the priestly formula.
-/
namespace Talmud.RansomClause
open Catalog

def bridge (v : Person) (obligation restoration : Prop) :=
  v = «rebbi-hiyya-b-aha» ∧ (obligation → restoration)

def ruling (report : Person) (claim : Bool → Prop) :=
  report = «rav-chiya-b-ashi» ∧ ¬ claim true ∧ ¬ claim false

theorem bothTimings (f : Bool → Prop)
    (h : ∀ before, bridge «rebbi-hiyya-b-aha» (f before) False) :
    ruling «rav-chiya-b-ashi» f := by
  exact ⟨rfl,(h true).2,(h false).2⟩

theorem priorCapture (f : Bool → Prop) (h : f true) :
    ¬ bridge «rebbi-hiyya-b-aha» (f true) False := by
  exact fun k => k.2 h

theorem differentClause :
    ∃ f, (∀ b, bridge «rebbi-hiyya-b-aha» (f b) True) ∧
    ¬ ruling «rav-chiya-b-ashi» f := by
  exact ⟨fun _ => True, by simp [bridge,ruling]⟩

end Talmud.RansomClause
