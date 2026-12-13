import VerifiedTalmud.Catalog
/-! 30a:4–5. The passage juxtaposes David’s words about the dead praising God and Solomon’s praise of the dead. In the model, after death active praise is absent while merit can still be recalled by invocation or a lasting enactment. Model the appeal to the patriarchs and the continuing observance of Moses’ enactments as alternative grounds. Losing either ground while retaining the conclusion in both tests requires the presence of both at the outset. -/
namespace Talmud.DavidAndSolomonOnThePraiseOfTheDead
open Catalog

def paragraph4 : List String := ["לא", "קשיא", "הא", "דקאמר", "דוד", "לא", "המתים", "יהללו", "יה", "הכי", "קאמר", "לעולם", "יעסוק", "אדם", "בתורה", "ובמצות", "קודם", "שימות", "שכיון", "שמת", "בטל", "מן", "התורה", "ומן", "המצות", "ואין", "להקב\"ה", "שבח", "בו", "והיינו", "דאמר", "ר'", "יוחנן", "מאי", "דכתיב", "(תהלים", "פח,", "ו)", "במתים", "חפשי", "כיון", "שמת", "אדם", "נעשה", "חפשי", "מן", "התורה", "ומן", "המצות"]
def paragraph5 : List String := ["ודקאמר", "שלמה", "ושבח", "אני", "את", "המתים", "שכבר", "מתו", "שכשחטאו", "ישראל", "במדבר", "עמד", "משה", "לפני", "הקב\"ה", "ואמר", "כמה", "תפלות", "ותחנונים", "לפניו", "ולא", "נענה", "וכשאמר", "(שמות", "לב,", "יג)", "זכור", "לאברהם", "ליצחק", "ולישראל", "עבדיך", "מיד", "נענה", "ולא", "יפה", "אמר", "שלמה", "ושבח", "אני", "את", "המתים", "שכבר", "מתו", "דבר", "אחר", "מנהגו", "של", "עולם", "שר", "ב\"ו", "גוזר", "גזרה", "ספק", "מקיימין", "אותה", "ספק", "אין", "מקיימין", "אותה", "ואם", "תמצי", "לומר", "מקיימין", "אותה", "בחייו", "מקיימין", "אותה", "במותו", "אין", "מקיימין", "אותה", "ואילו", "משה", "רבינו", "גזר", "כמה", "גזירות", "ותיקן", "כמה", "תקנות", "וקיימות", "הם", "לעולם", "ולעולמי", "עולמים", "ולא", "יפה", "אמר", "שלמה", "ושבח", "אני", "את", "המתים", "וגו'"]

def words : List String := paragraph4 ++ paragraph5
def acts (alive praises : Bool) := alive && praises
def remembered (invoked lasting : Bool) := invoked || lasting

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 4).take 1 = ["דוד"]) else
  if p = «king-solomon» then decide ((words.drop 50).take 1 = ["שלמה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 32).take 1 = ["יוחנן"]) else
  if p = «moses» then decide ((words.drop 61).take 1 = ["משה"]) else
  if p = «abraham» then decide ((words.drop 76).take 1 = ["לאברהם"]) else
  if p = «isaac» then decide ((words.drop 77).take 1 = ["ליצחק"]) else
  if p = «jacob» then decide ((words.drop 78).take 1 = ["ולישראל"]) else
  false

theorem textualCase (p i l : Bool) :
    (inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 4).take 5 = ["דוד", "לא", "המתים", "יהללו", "יה"] ∧
     (words.drop 49).take 6 = ["ודקאמר", "שלמה", "ושבח", "אני", "את", "המתים"] ∧
     (words.drop 75).take 7 = ["זכור", "לאברהם", "ליצחק", "ולישראל", "עבדיך", "מיד", "נענה"]) ∧
    ((acts false p = false ∧ remembered i l = true) ↔ i = true ∨ l = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases i <;> cases l <;> decide

theorem consequence (l i : Bool) :
    (inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 60).take 2 = ["עמד", "משה"] ∧
     (words.drop 120).take 6 = ["ואילו", "משה", "רבינו", "גזר", "כמה", "גזירות"] ∧
     (words.drop 129).take 5 = ["וקיימות", "הם", "לעולם", "ולעולמי", "עולמים"]) ∧
    ((remembered false l = true ∧ remembered i false = true) ↔ i = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> decide

end Talmud.DavidAndSolomonOnThePraiseOfTheDead
