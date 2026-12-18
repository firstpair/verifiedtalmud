import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 20b:7-8. Ifera Hurmiz’s second test of Rava distinguishes attribution of the last answer from the outward appearance of success.
MODEL: Read the final sample as one of the sixty. Contrast fifty-nine identifications plus the coincidental sign with an assumption of direct identification in every case. This models the narrative only.
-/
namespace Talmud.LastSampleDistinction
open Catalog

def test (v w : Person) (d s a : Nat) := v=«rava» ∧ w=«ifera-hurmiz» ∧ (d+1=60 ∧ s≤1 ∧ a=d+s)

def attribution7 : List String := ["אפרא", "הורמיז", "אמיה", "דשבור", "מלכא", "שדרה", "דמא", "לקמיה", "דרבא", "הוה", "יתיב", "רב", "עובדיה", "קמיה", "ארחיה", "אמר", "לה", "האי", "דם", "חימוד", "הוא", "אמרה", "ליה", "לבריה", "תא", "חזי", "כמה", "חכימי", "יהודאי", "א\"ל", "דלמא", "כסומא", "בארובה"]

def participant (p : Person) : Bool :=
  if p = «king-shapur» then decide ((attribution7.drop 3).take 2 = ["דשבור", "מלכא"]) else
  if p = «rav-ovadya-before-rava» then decide ((attribution7.drop 11).take 2 = ["רב", "עובדיה"]) else
  false

theorem criterion (d s a : Nat) (h : test «rava» «ifera-hurmiz» d s a) :
    (participant «king-shapur» = true ∧
     participant «rav-ovadya-before-rava» = true) ∧
    (a=59 ∨ a=60 ∧ s=1) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«ifera-hurmiz»] at * <;> grind

theorem boundary (d s a : Nat) (h : test «rava» «ifera-hurmiz» d s a) (q : a=60) :
    (participant «king-shapur» = true ∧
     participant «rav-ovadya-before-rava» = true) ∧
    (d<a ∧ ¬test «rava» «ifera-hurmiz» a 0 a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rava»,«ifera-hurmiz»] at * <;> grind

end Talmud.LastSampleDistinction
