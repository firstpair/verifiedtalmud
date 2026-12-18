import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 18a:12. Rabbah bar Avuh identifies the individual’s opportunity with the ten days from New Year to Atonement.
MODEL: Count the opening day as one. Use a discrete span with both named days included.
-/
namespace Talmud.TenDayApproach
open Catalog

def test (v : Person) (start day : Nat) := v=«rabbah-b-avuha» ∧ start≤day ∧ day<start+10

def attribution12 : List String := ["ביחיד", "אימת", "אמר", "רבה", "בר", "אבוה", "אלו", "עשרה", "ימים", "שבין", "ר\"ה", "ליוה\"כ", "(שמואל", "א", "כה,", "לח)", "ויהי", "כעשרת", "הימים", "ויגף", "ה'", "את", "נבל", "[י'", "ימים]", "מאי", "עבידתייהו", "אמר", "רב", "יהודה", "אמר", "רב", "כנגד", "עשר", "לגימות", "שנתן", "נבל", "לעבדי", "דוד", "(אמר)", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "אלו", "י'", "ימים", "שבין", "ר\"ה", "ליוה\"כ:"]

def participant (p : Person) : Bool :=
  if p = «naval» then decide ((attribution12.drop 21).take 2 = ["את", "נבל"]) else
  if p = «king-david» then decide ((attribution12.drop 37).take 2 = ["לעבדי", "דוד"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution12.drop 28).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution12.drop 30).take 3 = ["אמר", "רב", "כנגד"]) else
  if p = «rav-nachman-b-yaakov» then decide ((attribution12.drop 40).take 2 = ["רב", "נחמן"]) else
  false

theorem criterion (s d : Nat) :
    (participant «naval» = true ∧
     participant «king-david» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rav-nachman-b-yaakov» = true) ∧
    (test «rabbah-b-avuha» s d ∧ test «rabbah-b-avuha» s (d+9) ↔ d=s) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (s d n : Nat) (_h : test «rabbah-b-avuha» s d) :
    (participant «naval» = true ∧
     participant «king-david» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rav-nachman-b-yaakov» = true) ∧
    (test «rabbah-b-avuha» s (d+n) ↔ d-s+n≤9) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.TenDayApproach
