import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 76a:2. Rava restricts the location to which Shmuel’s conditional reopening test applies.
MODEL: Let l mark the specified location and r the stated counterfactual. Compare this particular ground for disqualification with an unqualified extension. Do not infer fitness on other grounds.
-/
namespace Talmud.ReopeningScopeRestriction
open Catalog

def test (v w : Person) (u l r : Prop) := v=«shmuel-(amora)» ∧ w=«rava» ∧ (r ∧ (u → l))

def attribution2 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "ניקב", "ונסתם", "כל", "שאילו", "נקרי", "ונקרע", "פסול", "ואי", "לאו", "כשר", "הוי", "בה", "רבא", "היכא", "אילימא", "למטה", "מעטרה", "אפי'", "נכרת", "נמי", "אלא", "בעטרה", "עצמה", "איתמר", "נמי", "אמר", "רב", "מרי", "בר", "מר", "אמר", "מר", "עוקבא", "אמר", "שמואל", "ניקב", "בעטרה", "עצמה", "ונסתם", "כל", "שאילו", "נקרי", "ונקרע", "פסול", "ואי", "לאו", "כשר"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution2.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «marei-b-mar» then decide ((attribution2.drop 31).take 4 = ["רב", "מרי", "בר", "מר"]) else
  if p = «mar-ukva» then decide ((attribution2.drop 36).take 2 = ["מר", "עוקבא"]) else
  false

theorem criterion (l r : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «marei-b-mar» = true ∧
     participant «mar-ukva» = true) ∧
    (test «shmuel-(amora)» «rava» False l r ∧ ¬test «shmuel-(amora)» «rava» True l r ↔ r ∧ ¬l) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«rava»] at * <;> grind

theorem boundary (u l : Prop) :
    (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «marei-b-mar» = true ∧
     participant «mar-ukva» = true) ∧
    ((test «shmuel-(amora)» «rava» u l True ↔ test «shmuel-(amora)» «rava» u l False) ↔ u ∧ ¬l) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«rava»] at * <;> grind

end Talmud.ReopeningScopeRestriction
