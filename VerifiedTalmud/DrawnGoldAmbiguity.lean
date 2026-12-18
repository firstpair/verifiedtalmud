import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 30b:13-15. Samuel cites the second lexical witness while the school’s discussion raises an alternative reading for gold.
MODEL: Model the semantic argument alone. A gold reading could denote thread or the proposed sense. The additional citation supports only the proposed sense for purposes of the argument.
-/
namespace Talmud.DrawnGoldAmbiguity
open Catalog

def test (v : Person) (g t s : Prop) := v=«shmuel-(amora)» ∧ ((g ∨ t) ∧ (s → g))

def attribution14 : List String := ["תנא", "דבי", "רבי", "ישמעאל", "ושחט", "אין", "ושחט", "אלא", "ומשך", "וכן", "הוא", "אומר", "(מלכים", "א", "י,", "טז)", "זהב", "שחוט", "ואומר", "חץ", "שחוט", "לשונם", "מרמה", "דבר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution14.drop 1).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem criterion (t s : Prop) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    (test «shmuel-(amora)» False t s ↔ t ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (g t : Prop) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    (test «shmuel-(amora)» g t False ∧ ¬test «shmuel-(amora)» g t True ↔ ¬g ∧ t) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.DrawnGoldAmbiguity
