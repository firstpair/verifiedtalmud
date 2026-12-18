import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 29a:6. Rav Pappa reports having tried the foregoing alternatives without obtaining relief until a later event.
MODEL: Use only the logic of a counterexample to universal success. Separate trying the earlier alternatives from the subsequent observation and draw no medical or causal conclusion.
-/
namespace Talmud.FailedRemedyInference
open Catalog

def test (v : Person) (a e : Prop) := v=«rav-pappa» ∧ (a → e)

def attribution6 : List String := ["רב", "אחא", "בריה", "דרבא", "שחיק", "להו", "לכולהו", "בהדי", "הדדי", "ושקיל", "ליה", "מלא", "חמש", "אצבעתיה", "ושתי", "ליה", "רב", "אשי", "שחיק", "כל", "חד", "וחד", "לחודיה", "ושקיל", "מלא", "אצבעיה", "רבתי", "ומלא", "אצבעיה", "זוטרתי", "אמר", "רב", "פפא", "אנא", "עבדי", "לכל", "הני", "ולא", "איתסאי", "עד", "דאמר", "לי", "ההוא", "טייעא", "אייתי", "כוזא", "חדתא", "ומלייה", "מיא", "ורמי", "ביה", "תרוודא", "דדובשא", "דתלי", "לה", "בי", "כוכבי", "ולמחר", "אישתי", "עבדי", "הכי", "ואיתסאי"]

def participant (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((attribution6.drop 0).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((attribution6.drop 16).take 2 = ["רב", "אשי"]) else
  false

theorem criterion (a e : Prop) :
    (participant «rav-aha-b-rava» = true ∧
     participant «rav-ashi» = true) ∧
    (¬test «rav-pappa» a e ↔ a ∧ ¬e) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a e l : Prop) (h : ¬test «rav-pappa» a e) :
    (participant «rav-aha-b-rava» = true ∧
     participant «rav-ashi» = true) ∧
    (¬test «rav-pappa» a e ∧ (test «rav-pappa» a (e ∨ l) ↔ l)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.FailedRemedyInference
