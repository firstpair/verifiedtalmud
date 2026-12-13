import VerifiedTalmud.Catalog
/-! 57b:1,5. Compare two three-entry lists as a literary classification. No claim about the predictive force of dreams. -/
namespace Talmud.KingsAndSages
open Catalog

def kings : List String := ["שלשה", "מלכים", "הם", "הרואה", "דוד", "בחלום", "יצפה", "לחסידות", "שלמה", "יצפה", "לחכמה", "אחאב", "ידאג", "מן", "הפורענות"]
def sages : List String := ["שלשה", "חכמים", "הם", "הרואה", "רבי", "בחלום", "יצפה", "לחכמה", "ראב\"ע", "יצפה", "לעשירות", "רבי", "ישמעאל", "בן", "אלישע", "ידאג", "מן", "הפורענות"]

inductive Theme where | piety | wisdom | warning | wealth deriving DecidableEq
open Theme
def king (p : Person) (t : Theme) :=
  (p = «king-david» ∧ t = piety) ∨ (p = «king-solomon» ∧ t = wisdom) ∨ (p = «ahab» ∧ t = warning)
def sage (p : Person) (t : Theme) :=
  (p = «rabi» ∧ t = wisdom) ∨ (p = «rabbi-elazar-b-azaryah» ∧ t = wealth) ∨ (p = «rabbi-yishmael-b-elisha» ∧ t = warning)

theorem matched (k s : Person) :
    (∃ t, king k t ∧ sage s t) ↔ (k = «king-solomon» ∧ s = «rabi») ∨ (k = «ahab» ∧ s = «rabbi-yishmael-b-elisha») := by
  unfold king sage
  constructor
  · rintro ⟨t,h⟩
    grind
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨wisdom,by decide⟩
    · exact ⟨warning,by decide⟩

theorem unmatched : king «king-david» piety ∧ sage «rabbi-elazar-b-azaryah» wealth ∧
    (∀ p, ¬ king p wealth) ∧ (∀ p, ¬ sage p piety) := by
  simp [king,sage]

theorem repeatedWarning : kings.drop 12 = sages.drop 15 ∧ kings.drop 12 = ["ידאג","מן","הפורענות"] := by decide

end Talmud.KingsAndSages
