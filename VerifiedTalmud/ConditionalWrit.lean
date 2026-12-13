import VerifiedTalmud.Catalog

namespace Talmud.ConditionalWrit
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 8:8:1–2.
MODELING: Distinguish writing and reconsideration from an unfulfilled conditional delivery. Compare the former ground of exclusion with Hiyya’s application of the House of Hillel only to ineffective instruments. Keep independent disabilities separate. -/

def barred (p : Person) (other written : Prop) :=
 other ∨ (written ∧ p≠«rabbi-chiyya»)

theorem gap (o w : Prop) : (o ∨ w) ∧ ¬barred «rabbi-chiyya» o w ↔ w ∧ ¬o := by
  unfold barred at *
  grind

theorem diagnose (o a w b : Prop) : barred «rabbi-chiyya» o w ∧ ¬barred «rabbi-chiyya» a b ↔ o ∧ ¬a := by
  unfold barred at *
  grind

end Talmud.ConditionalWrit
