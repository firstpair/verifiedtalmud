import VerifiedTalmud.Catalog

namespace Talmud.ConsentSilence
open Catalog

/- SOURCE: Jerusalem Kiddushin 3:6:1,3.
MODELING: Yohanan challenges the apparently different treatment of
silence. Model Yannai's answer by a distinction between requiring
express assent and treating silence as assent unless refused.
Consider the son's death before any instruction to the father. -/

inductive Setting where | express | fatherDied | sonDied deriving DecidableEq
inductive Answer where | yes | no | silent deriving DecidableEq

def accepts (source : Person) (s : Setting) (a : Answer) :=
  source = «rabbi-yannai» ∧ (a = .yes ∨ (a = .silent ∧ s ≠ .express))

theorem relevant (a : Answer) :
    (accepts «rabbi-yannai» .sonDied a ∧ ¬ accepts «rabbi-yannai» .express a) ↔ a = .silent := by
  cases a <;> simp [accepts]

theorem collapse (s t : Setting) :
    (∀ a, accepts «rabbi-yannai» s a ↔ accepts «rabbi-yannai» t a) ↔
    (s = .express ↔ t = .express) := by
  constructor
  · intro h
    have := h .silent
    simp [accepts] at this
    grind
  · unfold accepts
    grind

theorem noAnswerOnly :
    ¬ ∃ rule : Answer → Prop, ∀ s a, rule a ↔ accepts «rabbi-yannai» s a := by
  rintro ⟨_,h⟩
  have := (h .express .silent).symm.trans (h .fatherDied .silent)
  simp [accepts] at this

theorem instruction (ans : Answer) :
    ¬ accepts «rabbi-yannai» .sonDied ans ↔ ans = .no := by
  cases ans <;> simp [accepts]

end Talmud.ConsentSilence
