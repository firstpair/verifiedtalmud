import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 150b:5-10. Shmuel appeals to possible access. The objections are answered by distinguishing produce still attached and other independent barriers.
MODEL: Test a counterfactual change to the route alone. Assume the travel obstacle can be removed and keep independent barriers fixed.
-/
namespace Talmud.HypotheticalAccess
open Catalog

def possible (v : Person) (route blocked : Prop) :=
  v=«shmuel-(amora)» ∧ ¬blocked ∧ route

def attribution5 : List String := ["א\"ר", "יהודה", "אמר", "שמואל", "מותר", "לאדם", "לומר", "לחבירו", "לכרך", "פלוני", "אני", "הולך", "למחר", "שאם", "יש", "בורגנין", "הולך"]
def attribution7 : List String := ["והתני", "ר'", "אושעיא", "אין", "מחשיכין", "על", "התחום", "להביא", "תבן", "וקש", "בשלמא", "קש", "משכחת", "לה", "במחובר", "אלא", "תבן", "היכי", "משכחת", "לה", "בתיבנא", "סריא"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution5.drop 1).take 1 = ["יהודה"]) else
  if p = «rabbi-oshaya» then decide ((attribution7.drop 2).take 1 = ["אושעיא"]) else
  false

theorem distinction (r b : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-oshaya» = true) ∧
    (¬possible «shmuel-(amora)» r b ∧ possible «shmuel-(amora)» True b ↔ ¬r ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  simp [possible] <;> grind

theorem invariant (b : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-oshaya» = true) ∧
    ((∀ r, ¬possible «shmuel-(amora)» r b) ↔ b) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h; simpa [possible] using h True
  · intro h r; simp [possible,h]

end Talmud.HypotheticalAccess
