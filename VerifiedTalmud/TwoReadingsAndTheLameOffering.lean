import VerifiedTalmud.Catalog
/-! 67a:11, 67a:13. Compare Rav Ḥisda’s two reports of Rabbi Yonatan. Track return in kind and the additional fifth where otherwise due. Both restrict the fifth to one’s own robbery. Only the first recognizes a change of form here. Ulla compares the stolen animal with a lame animal. Restrict the test to these defects and vary despair without a new act or change in the animal. -/
namespace Talmud.TwoReadingsAndTheLameOffering
open Catalog

def paragraph11 : List String := ["א\"כ", "ניכתוב", "רחמנא", "והשיב", "את", "גזילו", "אשר", "גזל", "למה", "לי", "למכתב", "ש\"מ", "תרתי"]
def paragraph13 : List String := ["אמר", "עולא", "מניין", "ליאוש", "שאינו", "קונה", "שנאמר", "(מלאכי", "א,", "יג)", "והבאתם", "גזול", "את", "הפסח", "ואת", "החולה", "גזול", "דומיא", "דפסח", "מה", "פסח", "דלית", "ליה", "תקנתא", "כלל"]
def context67ap9 : List String := ["אמר", "רב", "חסדא", "א\"ר", "יונתן", "מניין", "לשנוי", "שהוא", "קונה", "שנאמר", "(ויקרא", "ה,", "כג)", "והשיב", "את", "הגזלה", "מה", "ת\"ל", "אשר", "גזל", "אם", "כעין", "שגזל", "יחזיר", "ואם", "לאו", "דמים", "בעלמא", "בעי", "שלומי"]
def context67ap10 : List String := ["האי", "אשר", "גזל", "מיבעי", "למעוטי", "גזל", "אביו", "שאינו", "מוסיף", "חומש", "על", "גזל", "אביו"]
def context67ap12 : List String := ["ואיכא", "דאמרי", "אמר", "רב", "חסדא", "א\"ר", "יונתן", "מניין", "לשנויי", "שאינו", "קונה", "שנאמר", "והשיב", "את", "הגזילה", "מ\"מ", "והא", "כתיב", "אשר", "גזל", "ההוא", "מיבעי", "ליה", "על", "גזילו", "שלו", "מוסיף", "חומש", "ואין", "מוסיף", "חומש", "על", "גזל", "אביו:"]
def context67bp1 : List String := ["אף", "גזול", "דלית", "ליה", "תקנתא", "לא", "שנא", "לפני", "יאוש", "ולא", "שנא", "אחר", "יאוש"]
def words : List String := paragraph11 ++ paragraph13

def obligations (twoReadings changed own : Bool) := ((!twoReadings || !changed), own)
def fit (stolen lame _despair : Bool) := !stolen && !lame

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context67ap9.drop 0).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-yonatan» then decide ((context67ap9.drop 3).take 2 = ["א\"ר", "יונתן"]) else
  if p = «ulla» then decide ((words.drop 13).take 2 = ["אמר", "עולא"]) else
  false

theorem twoInferences (changed own : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (context67ap10.drop 7).take 6 = ["שאינו", "מוסיף", "חומש", "על", "גזל", "אביו"] ∧
     (context67ap12.drop 7).take 4 = ["מניין", "לשנויי", "שאינו", "קונה"] ∧
     (words.drop 3).take 10 = ["והשיב", "את", "גזילו", "אשר", "גזל", "למה", "לי", "למכתב", "ש\"מ", "תרתי"]) ∧
    ((obligations true changed own ≠ obligations false changed own ↔ changed = true) ∧ (obligations true changed own).2 = own) := by
  refine ⟨by decide, ?_⟩
  cases changed <;> cases own <;> decide

theorem offering (despair : Bool) :
    (inPassage «ulla» = true ∧
     (context67bp1.drop 5).take 8 = ["לא", "שנא", "לפני", "יאוש", "ולא", "שנא", "אחר", "יאוש"] ∧
     (words.drop 15).take 4 = ["מניין", "ליאוש", "שאינו", "קונה"] ∧
     (words.drop 29).take 9 = ["גזול", "דומיא", "דפסח", "מה", "פסח", "דלית", "ליה", "תקנתא", "כלל"]) ∧
    (fit true false despair = fit false true despair ∧ fit true false despair = false ∧ fit false false despair = true) := by
  refine ⟨by decide, ?_⟩
  cases despair <;> decide

end Talmud.TwoReadingsAndTheLameOffering
