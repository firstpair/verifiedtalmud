import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 116a:8. Yose distinguishes divine names in the weekday treatment of these scrolls while Tarfon’s declaration does not preserve them separately.
MODEL: Count only names reserved for separate burial. Assume each recorded occurrence can be counted individually.
-/
namespace Talmud.TextNameSeparation
open Catalog

def test (v : Person) (names reserved : Nat) := v=«rabbi-yose-b-chalafta» ∧ reserved=names ∨ v=«rabbi-tarfon» ∧ reserved=0

def attribution8 : List String := ["גופא", "הגליונים", "וספרי", "מינין", "אין", "מצילין", "אותם", "מפני", "הדליקה", "רבי", "יוסי", "אומר", "בחול", "קודר", "את", "האזכרות", "שבהן", "וגונזן", "והשאר", "שורפן", "א\"ר", "טרפון", "אקפח", "את", "בני", "שאם", "יבאו", "לידי", "שאני", "אשרוף", "אותם", "ואת", "האזכרות", "שבהן", "שאפי'", "אדם", "רודף", "אחריו", "להורגו", "ונחש", "רץ", "להכישו", "נכנס", "לבית", "ע\"ז", "ואין", "נכנס", "לבתיהן", "של", "אלו", "שהללו", "מכירין", "וכופרין", "והללו", "אין", "מכירין", "וכופרין", "ועליהן", "הכתוב", "אומר", "(ישעיהו", "נז,", "ח)", "[ו]", "אחר", "הדלת", "והמזוזה", "שמת", "זכרונך"]

def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((attribution8.drop 60).take 3 = ["(ישעיהו", "נז,", "ח)"]) else
  false

theorem criterion (n r : Nat) :
    (participant «isaiah» = true) ∧
    (test «rabbi-yose-b-chalafta» n r ∧ test «rabbi-tarfon» n r ↔ n=0 ∧ r=0) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-tarfon»] at * <;> grind

theorem boundary (n a b : Nat) (_h : test «rabbi-yose-b-chalafta» n a) (_k : test «rabbi-tarfon» n b) :
    (participant «isaiah» = true) ∧
    (a-b=n ∧ (a>b ↔ 0<n)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yose-b-chalafta»,«rabbi-tarfon»] at * <;> grind

end Talmud.TextNameSeparation
