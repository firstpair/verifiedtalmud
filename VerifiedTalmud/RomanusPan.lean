import VerifiedTalmud.Catalog

namespace Talmud.RomanusPan
open Catalog

/- SOURCE: Shabbat 47a:2–5.
MODELING: Only the proposed explanations of Romanus’s permission. A bit must be significant to support the fruit analogy. Rava’s two objections concern the chamber-pot comparison. Ashes are tested as an independent usable item. The size comparison in the clothing objection is represented by two hypothetical household thresholds, without assigning numerical values. -/

def content (bits significant : Prop) := bits ∧ significant
def pot (dirty exposed : Prop) := dirty ∧ exposed
def explanation (recipient : Person) (b s d e ash : Prop) :=
  recipient = «rabbi-romanus» ∧ (content b s ∨ pot d e ∨ ash)

theorem isolate (b s d e ash : Prop) (h : ¬ s) (k : ¬ d ∨ ¬ e) :
    explanation «rabbi-romanus» b s d e ash ↔ ash := by
  rcases k with a | a <;> simp [explanation,content,pot,h,a]

theorem bitsAlone (s : Prop) :
    explanation «rabbi-romanus» True s False False False ↔ s := by
  simp [explanation,content,pot]

theorem distinguishes :
    explanation «rabbi-romanus» False False False False True ∧
    ¬ explanation «rabbi-romanus» True False False False False := by
  simp [explanation,content,pot]


theorem householdGap (small large n : Nat) :
    explanation «rabbi-romanus» True (small ≤ n) False False False ∧
      ¬ explanation «rabbi-romanus» True (large ≤ n) False False False ↔
      small ≤ n ∧ n < large := by
  rw [bitsAlone,bitsAlone]
  omega

theorem noUniformStandard (small large : Nat) (lt : small < large) :
    ¬ ∃ test : Nat → Prop, ∀ n,
      (test n ↔ explanation «rabbi-romanus» True (small ≤ n) False False False) ∧
      (test n ↔ explanation «rabbi-romanus» True (large ≤ n) False False False) := by
  rintro ⟨test,all⟩
  have gap := (householdGap small large small).mpr ⟨Nat.le_refl _,lt⟩
  exact gap.2 ((all small).2.mp ((all small).1.mpr gap.1))

end Talmud.RomanusPan
