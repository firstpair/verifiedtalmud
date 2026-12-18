import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RoyalAndPersonalDelay
open Catalog

/- SOURCE: Sotah 9a:10–12.
MODELING: Compare the king's dismissal condition with the personal full-measure condition. Where both are applied, assume both times exist and neither condition is sufficient. Preserve the alternative attachment in the intervening paragraph. -/

def royal (judgment : Nat) (dismissal : Nat) := dismissal≤judgment

def personal (judgment : Nat) (fullMeasure : Nat) := fullMeasure≤judgment

def attribution10 : List String := ["אלא", "אי", "איתמר", "הכי", "איתמר", "א\"ר", "חיננא", "בר", "פפא", "אין", "הקב\"ה", "נפרע", "מן", "המלך", "עד", "שעת", "שילוחו", "שנאמר", "בסאסאה", "בשלחה", "תריבנה", "וגו'"]
def attribution11 : List String := ["אמימר", "מתני", "להא", "דרב", "חיננא", "בר", "פפא", "אהא", "מאי", "דכתיב", "(מלאכי", "ג,", "ו)", "כי", "אני", "ה'", "לא", "שניתי", "ואתם", "בני", "יעקב", "לא", "כליתם", "אני", "ה'", "לא", "שניתי", "לא", "הכיתי", "לאומה", "ושניתי", "לה", "ואתם", "בני", "יעקב", "לא", "כליתם", "היינו", "דכתיב", "(דברים", "לב,", "כג)", "חצי", "אכלה", "בם", "חצי", "כלין", "והן", "אינן", "כלין"]
def attribution12 : List String := ["אמר", "רב", "המנונא", "אין", "הקב\"ה", "נפרע", "מן", "האדם", "עד", "שתתמלא", "סאתו", "שנאמר", "(איוב", "כ,", "כב)", "במלאות", "ספקו", "יצר", "לו", "וגו'"]

def participant (p : Person) : Bool :=
  if p = «rebbi-hananiah-b-pappus» then decide ((attribution10.drop 5).take 4 = ["א\"ר", "חיננא", "בר", "פפא"]) else
  if p = «amemar» then decide ((attribution11.drop 0).take 1 = ["אמימר"]) else
  if p = «malachi» then decide ((attribution11.drop 10).take 1 = ["(מלאכי"]) else
  if p = «jacob» then decide ((attribution11.drop 18).take 6 = ["ואתם", "בני", "יעקב", "לא", "כליתם", "אני"]) else
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution12.drop 1).take 2 = ["רב", "המנונא"]) else
  if p = «book-of-job» then decide ((attribution12.drop 12).take 1 = ["(איוב"]) else
  false

theorem earliestJointTime (judgment : Nat) (dismissal : Nat) (fullMeasure : Nat) : (participant «rebbi-hananiah-b-pappus» = true ∧
     participant «amemar» = true ∧
     participant «malachi» = true ∧
     participant «jacob» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «book-of-job» = true) ∧
    (royal judgment dismissal ∧ personal judgment fullMeasure ↔ max dismissal fullMeasure≤judgment) := by
  refine ⟨by decide, ?_⟩
  unfold royal personal
  omega

theorem divergence (judgment : Nat) (dismissal : Nat) (fullMeasure : Nat) : (participant «rebbi-hananiah-b-pappus» = true ∧
     participant «amemar» = true ∧
     participant «malachi» = true ∧
     participant «jacob» = true ∧
     participant «rav-hamnuna-unspecified-bavli» = true ∧
     participant «book-of-job» = true) ∧
    (royal judgment dismissal → ¬personal judgment fullMeasure → dismissal<fullMeasure ∧ judgment-dismissal<fullMeasure-dismissal) := by
  refine ⟨by decide, ?_⟩
  unfold royal personal at *
  grind

end Talmud.RoyalAndPersonalDelay
