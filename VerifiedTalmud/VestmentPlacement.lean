import VerifiedTalmud.Catalog

/-!
SOURCE: Tamid 25b:3. The anonymous Mishnah says תחת ראשיהם. Tamid 27a:16–17 reads this as beside the head and Rav Pappa draws an analogy. Tamid 27b:3–4 challenges the literal reading and offers two defenses.
MODEL: test just the objection from mixed fibers. No conclusion about other forms of benefit.
-/
namespace Talmud.VestmentPlacement
open Catalog

def alongside (v : Person) (under : Prop) :=
  v = «rav-pappa» ∧ ¬under

def stiffDefense (v : Person) (under stiff : Prop) :=
  v = «rav-ashi» ∧ under ∧ stiff

def admissible (under mixed stiff : Prop) := ¬ (under ∧ mixed ∧ ¬ stiff)

theorem readings (u m s : Prop) :
    admissible u m s ↔
      alongside «rav-pappa» u ∨ (u ∧ ¬m) ∨ stiffDefense «rav-ashi» u s := by
  simp [admissible,alongside,stiffDefense]
  grind

theorem decisive (m s : Prop) :
    (∀ u, admissible u m s → alongside «rav-pappa» u) ↔ m ∧ ¬s := by
  simp [admissible,alongside]
  constructor
  · intro h
    have := h True
    grind
  · grind

theorem literalSurvives (m s : Prop) :
    (admissible True m s ∧ ¬ alongside «rav-pappa» True ∧ m) ↔
      m ∧ stiffDefense «rav-ashi» True s := by
  simp [admissible,alongside,stiffDefense]
  grind

end Talmud.VestmentPlacement
