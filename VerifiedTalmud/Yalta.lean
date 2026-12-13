import VerifiedTalmud.Catalog

/-! Niddah 20b:11–19. MODELING: separate removal of the obstacle
of deference from positive grounds for the decision. A report about a
lost sample and a report of a prior ruling are different questions.
No disposition of the open question is imposed. -/
namespace Talmud.Yalta
open Catalog

structure Evidence where
  ordinary : Prop
  eyePain : Prop
  learned : Prop

def caseOf (witness first second : Person) : Prop :=
  witness = «yalta» ∧ first = «rabbah-bar-bar-chanah» ∧ second = «rav-yitzhak-b-rav-yehudah»

def reconsider (e : Evidence) := e.ordinary ∧ e.eyePain

-- The proposed inference treats the report as sufficient.
-- The reply supplies independent learning even if the report is insufficient.
def pure (sufficient : Prop) (e : Evidence) : Prop :=
  reconsider e ∧ (sufficient ∨ e.learned)

def fits (witness first second : Person) (sufficient : Prop) (e : Evidence) :=
  caseOf witness first second ∧ ¬ pure sufficient {e with ordinary := False, eyePain := False} ∧
  pure sufficient e

theorem sequence (s : Prop) (e : Evidence) :
    fits «yalta» «rabbah-bar-bar-chanah» «rav-yitzhak-b-rav-yehudah» s e ↔
    (e.ordinary ∧ e.eyePain) ∧ (s ∨ e.learned) := by
  simp [fits, caseOf, pure, reconsider]

theorem deference (s : Prop) (e : Evidence)
    : ¬ pure s {e with eyePain := False} ∧
      ¬ pure s {e with ordinary := False} := by
  simp [pure, reconsider]

theorem disputed_ground (e : Evidence) :
    (fits «yalta» «rabbah-bar-bar-chanah» «rav-yitzhak-b-rav-yehudah» True e ∧
     ¬ fits «yalta» «rabbah-bar-bar-chanah» «rav-yitzhak-b-rav-yehudah» False e) ↔
     reconsider e ∧ ¬ e.learned := by
  simp only [sequence, reconsider]
  grind

theorem independent (e : Evidence) (h : e.learned) (s t : Prop) :
    fits «yalta» «rabbah-bar-bar-chanah» «rav-yitzhak-b-rav-yehudah» s e ↔
    fits «yalta» «rabbah-bar-bar-chanah» «rav-yitzhak-b-rav-yehudah» t e := by
  simp [sequence, h]

theorem needed_without_report (e : Evidence) (s : Prop)
    (f : fits «yalta» «rabbah-bar-bar-chanah» «rav-yitzhak-b-rav-yehudah» s e)
    (n : ¬ s) : e.learned :=
  ((sequence s e).mp f).2.resolve_left n

inductive Question where
  | lost | priorRuling
open Question

def consistent (trust : Question → Prop) (e : Evidence) :=
  trust lost ∧ fits «yalta» «rabbah-bar-bar-chanah» «rav-yitzhak-b-rav-yehudah» (trust priorRuling) e

theorem report_open (e : Evidence) :
    (∀ s : Prop, ∃ trust, consistent trust e ∧ (trust priorRuling ↔ s)) ↔
    reconsider e ∧ e.learned := by
  constructor
  · intro h
    obtain ⟨t,⟨_,f⟩,n⟩ := h False
    exact ⟨((sequence _ e).mp f).1, needed_without_report e _ f n.mp⟩
  · intro h s
    exact ⟨(fun | lost => True | priorRuling => s),
      ⟨trivial,(sequence s e).mpr ⟨h.1,.inr h.2⟩⟩,Iff.rfl⟩

theorem no_inference :
    ¬ (∀ t : Question → Prop, t lost →
      fits «yalta» «rabbah-bar-bar-chanah» «rav-yitzhak-b-rav-yehudah» (t priorRuling)
        ⟨True, True, True⟩ → t priorRuling) := by
  intro h
  obtain ⟨t,⟨hl,hf⟩,hn⟩ := (report_open ⟨True,True,True⟩).mpr
    ⟨⟨trivial,trivial⟩,trivial⟩ False
  exact hn.mp (h t hl hf)

end Talmud.Yalta
