import VerifiedTalmud.Catalog
/-! 55a:8–12. In the discussion of Rabbi Yoḥanan ben Gudgeda’s testimony, distinguish the feared feeding of a fully competent woman. In that scenario the concern reaches rabbinic produce through possible escalation to Torah teruma. Assume ordinary return of the intact stolen object when loose. Beit Shammai requires physical return even after construction. Beit Hillel allows payment of value to facilitate restitution. -/
namespace Talmud.FromTerumaToTheEmbeddedBeam
open Catalog

def paragraph8 : List String := ["ועל", "קטנה", "בת", "ישראל:", "ואילו", "חרשת", "לא", "אכלה", "מ\"ט", "גזירה", "שמא", "יאכיל", "חרש", "בחרשת"]
def paragraph9 : List String := ["וליכול", "קטן", "אוכל", "נבלות", "הוא"]
def paragraph10 : List String := ["גזרה", "שמא", "יאכיל", "חרש", "בפיקחת"]
def paragraph11 : List String := ["ולאכול", "בתרומה", "דרבנן", "גזירה", "שמא", "אתי", "לאכולי", "בתרומה", "דאורייתא:"]
def paragraph12 : List String := ["ועל", "המריש", "הגזול", "שבנאו:", "תנו", "רבנן", "גזל", "מריש", "ובנאו", "בבירה", "ב\"ש", "אומרים", "מקעקע", "כל", "הבירה", "כולה", "ומחזיר", "מריש", "לבעליו", "וב\"ה", "אומרים", "אין", "לו", "אלא", "דמי", "מריש", "בלבד", "משום", "תקנת", "השבין:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
def context55ap2 : List String := ["מתני׳", "העיד", "רבי", "יוחנן", "בן", "גודגדא", "על", "החרשת", "שהשיאה", "אביה", "שהיא", "יוצאה", "בגט"]
def context55ap3 : List String := ["ועל", "קטנה", "בת", "ישראל", "שנשאת", "לכהן", "שאוכלת", "בתרומה", "ואם", "מתה", "בעלה", "יורשה"]
def context55ap4 : List String := ["ועל", "המריש", "הגזול", "שבנאו", "בבירה", "שיטול", "את", "דמיו", "מפני", "תקנת", "השבים"]
def concern (competent torah escalation : Bool) := competent && (torah || escalation)
def restoreObject (hillel built : Bool) := !hillel || !built
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-gudgada» then decide ((context55ap2.drop 2).take 4 = ["רבי", "יוחנן", "בן", "גודגדא"]) else
  false

theorem textualCase (capable escalation : Bool) :
    (inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 4).take 4 = ["ואילו", "חרשת", "לא", "אכלה"] ∧
     (words.drop 15).take 4 = ["קטן", "אוכל", "נבלות", "הוא"] ∧
     (words.drop 19).take 5 = ["גזרה", "שמא", "יאכיל", "חרש", "בפיקחת"] ∧
     (words.drop 27).take 6 = ["גזירה", "שמא", "אתי", "לאכולי", "בתרומה", "דאורייתא:"]) ∧
    (((context55ap3.drop 4).take 4 = ["שנשאת", "לכהן", "שאוכלת", "בתרומה"]) ∧ (concern capable false escalation ≠ concern capable false false ↔ capable = true ∧ escalation = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases capable <;> cases escalation <;> decide

theorem consequence (built : Bool) :
    (inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 39).take 4 = ["גזל", "מריש", "ובנאו", "בבירה"] ∧
     (words.drop 45).take 7 = ["מקעקע", "כל", "הבירה", "כולה", "ומחזיר", "מריש", "לבעליו"] ∧
     (words.drop 54).take 9 = ["אין", "לו", "אלא", "דמי", "מריש", "בלבד", "משום", "תקנת", "השבין:"]) ∧
    (((context55ap4.drop 5).take 6 = ["שיטול", "את", "דמיו", "מפני", "תקנת", "השבים"]) ∧ (restoreObject false built ≠ restoreObject true built ↔ built = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases built <;> decide

end Talmud.FromTerumaToTheEmbeddedBeam
