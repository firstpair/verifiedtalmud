import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 19b:10. Recording the positive command and the prohibition separately distinguishes Rava and Rav Aḥa bar Yaakov exactly for the idle speech under discussion. Collapsing the two coordinates into a single judgment of transgression makes the classifications agree. The judgment alone cannot identify the teacher. -/
namespace Talmud.TwoKindsOfSpeechObligation
open Catalog

def words : List String := ["רבי", "אחא", "אומר", "ודברת", "בם", "עשה", "אותן", "קבע", "ואל", "תעשם", "עראי", "אמר", "רבא", "השח", "שיחת", "חולין", "עובר", "בעשה", "שנאמר", "ודברת", "בם", "בם", "ולא", "בדברים", "אחרים", "רב", "אחא", "בר", "יעקב", "אמר", "עובר", "בלאו", "שנאמר", "(קהלת", "א,", "ח)", "כל", "הדברים", "יגעים", "לא", "יוכל", "איש", "לדבר"]

def classification (p : Person) (idle : Bool) := (decide (p = «rava») && idle, decide (p = «rav-aha-b-yaakov») && idle)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 25).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 0).take 2 = ["רבי", "אחא"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rav-aha» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 11).take 7 = ["אמר", "רבא", "השח", "שיחת", "חולין", "עובר", "בעשה"] ∧
     (words.drop 25).take 7 = ["רב", "אחא", "בר", "יעקב", "אמר", "עובר", "בלאו"]) ∧
    (classification «rava» s ≠ classification «rav-aha-b-yaakov» s ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (participant «rav-aha» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 19).take 6 = ["ודברת", "בם", "בם", "ולא", "בדברים", "אחרים"] ∧
     (words.drop 36).take 7 = ["כל", "הדברים", "יגעים", "לא", "יוכל", "איש", "לדבר"]) ∧
    (((classification «rava» s).1 || (classification «rava» s).2) = ((classification «rav-aha-b-yaakov» s).1 || (classification «rav-aha-b-yaakov» s).2))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoKindsOfSpeechObligation
