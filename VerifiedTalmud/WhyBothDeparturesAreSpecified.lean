import VerifiedTalmud.Catalog
import VerifiedTalmud.CrossingTheMisuseBoundary
/-! 6b:9. Rabbi Eliezer retains liability on the meat while Rabbi Akiva removes it. Even fixing the former answer leaves both values of the power to impose liability consistent with the observation. Fix Rabbi Akiva’s imposition on the altar portions. Either result for previously liable meat is still possible. Combining both observations reconstructs both powers uniquely. -/
namespace Talmud.WhyBothDeparturesAreSpecified
open Catalog

def words : List String := ["גמ׳", "והני", "תרתי", "למה", "לי"]
def context6bp8 : List String := ["רבי", "אליעזר", "אומר", "אין", "מועלין", "בהן", "ואין", "חייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא", "רבי", "עקיבא", "אומר", "מועלין", "בהן", "וחייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא"]
def context6bp1 : List String := ["מתני׳", "בשר", "קדשי", "קדשים", "שיצא", "לפני", "זריקת", "דמים"]
def context6bp2 : List String := ["ר'", "אליעזר", "אומר", "מועלין", "בו", "ואין", "חייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא"]
def context6bp3 : List String := ["ר\"ע", "אומר", "אין", "מועלין", "בו", "וחייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא"]
def context6bp7 : List String := ["אימורי", "קדשים", "קלים", "שיצאו", "לפני", "זריקת", "דמים"]
def context6bp10 : List String := ["צריכי", "דאי", "איתמר", "בקדשי", "קדשים", "הוה", "אמינא", "בהא", "קא", "אמר", "ר'", "אליעזר", "מועלין", "בו", "משום", "דזריקה", "כתיקנה", "מפקא", "מידי", "מעילה", "שלא", "כתיקנה", "לא", "מפקא", "מידי", "מעילה"]
def context6bp11 : List String := ["אבל", "לאיתויי", "לידי", "מעילה", "מודי", "לר\"ע", "דאפילו", "שלא", "כתיקנה", "מייתא", "לידי", "מעילה"]
def context6bp12 : List String := ["ואי", "איתמר", "גבי", "קדשים", "קלים", "הוה", "אמינא", "גבי", "קדשים", "קלים", "הוא", "דאמר", "ר\"ע", "מועלין", "בהן", "דאפילו", "זריקה", "שלא", "כתיקנה", "מייתא", "לידי", "מעילה"]
def context6bp13 : List String := ["אבל", "קדשי", "קדשים", "דלאפוקי", "הוא", "שלא", "כתיקנה", "לא", "מפקא", "מידי", "מעילה", "קמ\"ל"]


open CrossingTheMisuseBoundary
def observations (release impose : Bool) :=
  (status true true release impose, status false true release impose)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context6bp8.drop 0).take 3 = ["רבי", "אליעזר", "אומר"]) else
  if p = «rabbi-akiva» then decide ((context6bp8.drop 13).take 3 = ["רבי", "עקיבא", "אומר"]) else
  false

theorem firstAlone (i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context6bp1.drop 1).take 7 = ["בשר", "קדשי", "קדשים", "שיצא", "לפני", "זריקת", "דמים"] ∧
     (context6bp2.drop 3).take 9 = ["מועלין", "בו", "ואין", "חייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא"] ∧
     (context6bp3.drop 2).take 9 = ["אין", "מועלין", "בו", "וחייבין", "עליו", "משום", "פיגול", "ונותר", "וטמא"] ∧
     (context6bp10.drop 20).take 6 = ["שלא", "כתיקנה", "לא", "מפקא", "מידי", "מעילה"] ∧
     (context6bp11.drop 6).take 6 = ["דאפילו", "שלא", "כתיקנה", "מייתא", "לידי", "מעילה"] ∧
     (words.drop 1).take 4 = ["והני", "תרתי", "למה", "לי"]) ∧
    ((observations false i).1 = true ∧ (observations false i).2 = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem secondAlone (r i u v : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context6bp7.drop 0).take 7 = ["אימורי", "קדשים", "קלים", "שיצאו", "לפני", "זריקת", "דמים"] ∧
     (context6bp12.drop 15).take 7 = ["דאפילו", "זריקה", "שלא", "כתיקנה", "מייתא", "לידי", "מעילה"] ∧
     (context6bp13.drop 5).take 7 = ["שלא", "כתיקנה", "לא", "מפקא", "מידי", "מעילה", "קמ\"ל"] ∧
     (words.drop 1).take 4 = ["והני", "תרתי", "למה", "לי"]) ∧
    ((observations r true).2 = true ∧ (observations r i = observations u v ↔ r = u ∧ i = v)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> cases u <;> cases v <;> decide

end Talmud.WhyBothDeparturesAreSpecified
