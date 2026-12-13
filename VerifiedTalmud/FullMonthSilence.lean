import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 24a:16. Abaye infers absence of sanctification from the Mishnah's silence. The response in :17 offers an independent reason to mention extension.
MODEL: Formalize the inference from the wording alone. Assume silence rules out a further declaration only when the statement is exhaustive.
-/
namespace Talmud.FullMonthSilence
open Catalog

def readAs (v : Person) (exhaustive later : Prop) :=
  v=«abaye» ∧ (exhaustive → ¬later)

theorem entails (e : Prop) :
    (∀ l, readAs «abaye» e l → ¬l) ↔ e := by
  constructor
  · intro h; apply Classical.byContradiction; intro n; exact h True ⟨rfl,fun e => (n e).elim⟩ trivial
  · exact fun h _ r => r.2 h

theorem alternative :
    readAs «abaye» False True ∧ readAs «abaye» False False ∧ ¬readAs «abaye» True True := by
  simp [readAs]

end Talmud.FullMonthSilence
