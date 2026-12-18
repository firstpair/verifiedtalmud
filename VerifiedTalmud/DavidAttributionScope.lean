import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 117a:8. Rabbi Meir reads the verse as attributing all praises in Psalms to David.
MODEL: Track recitation for two candidate praises independently of who first composed them, varying membership in the collection.
-/
namespace Talmud.DavidAttributionScope
open Catalog

def test (v w : Person) (a b x y : Prop) := v=«rabbi-meir» ∧ w=«king-david» ∧ ((a → x) ∧ (b → y))

def attribution8 : List String := ["תניא", "היה", "ר\"מ", "אומר", "כל", "תושבחות", "האמורות", "בספר", "תהלים", "כלן", "דוד", "אמרן", "שנאמר", "(תהלים", "עב,", "כ)", "כלו", "תפלות", "דוד", "בן", "ישי", "אל", "תיקרי", "כלו", "אלא", "כל", "אלו"]

def participant (p : Person) : Bool :=
  if p = «jesse» then decide ((attribution8.drop 20).take 1 = ["ישי"]) else
  false

theorem criterion (a b x y : Prop) (q : test «rabbi-meir» «king-david» a b x y) (k : ¬x) :
    (participant «jesse» = true) ∧
    (¬a ∧ test «rabbi-meir» «king-david» False b False y) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«king-david»] at * <;> grind

theorem boundary (a b x y : Prop) :
    (participant «jesse» = true) ∧
    (test «rabbi-meir» «king-david» a b x y ∧ test «rabbi-meir» «king-david» a b (¬x) (¬y) ↔ ¬a ∧ ¬b) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«king-david»] at * <;> grind

end Talmud.DavidAttributionScope
