import VerifiedTalmud.Catalog
/-! 44a:8–11. Assume integral units and three equal shares after setting the bedding aside. Count it once among the items she takes. Follow the same bedding through the narrative at Hiyya’s school. The note is evidence, with no monetary value assigned. -/
namespace Talmud.ThreeSharesAndTheReservedBedding
open Catalog

def paragraph8 : List String := ["אמרה", "לו", "איני", "מניחך", "עד", "שתאמר", "לי", "מה", "שמך", "ומה", "שם", "עירך", "ומה", "שם", "רבך", "ומה", "שם", "מדרשך", "שאתה", "למד", "בו", "תורה", "כתב", "ונתן", "בידה"]
def paragraph9 : List String := ["עמדה", "וחילקה", "כל", "נכסיה", "שליש", "למלכות", "ושליש", "לעניים", "ושליש", "נטלה", "בידה", "חוץ", "מאותן", "מצעות"]
def paragraph10 : List String := ["ובאת", "לבית", "מדרשו", "של", "ר'", "חייא", "אמרה", "לו", "רבי", "צוה", "עלי", "ויעשוני", "גיורת", "אמר", "לה", "בתי", "שמא", "עיניך", "נתת", "באחד", "מן", "התלמידים", "הוציאה", "כתב", "מידה", "ונתנה", "לו", "אמר", "לה", "לכי", "זכי", "במקחך"]
def paragraph11 : List String := ["אותן", "מצעות", "שהציעה", "לו", "באיסור", "הציעה", "לו", "בהיתר", "זה", "מתן", "שכרו", "בעה\"ז", "ולעה\"ב", "איני", "יודע", "כמה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev portion (wealth bedding : Nat) := (wealth - bedding) / 3
abbrev carried (wealth bedding : Nat) := portion wealth bedding + bedding

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 43).take 2 = ["ר'", "חייא"]) else
  false

theorem textualCase (w s b : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 22).take 3 = ["כתב", "ונתן", "בידה"] ∧
     (words.drop 29).take 10 = ["שליש", "למלכות", "ושליש", "לעניים", "ושליש", "נטלה", "בידה", "חוץ", "מאותן", "מצעות"]) ∧
    (w = 3*s+b → 2 * portion w b + carried w b = w) := by
  refine ⟨by decide, ?_⟩
  unfold carried portion; omega

theorem consequence (w b : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 39).take 6 = ["ובאת", "לבית", "מדרשו", "של", "ר'", "חייא"] ∧
     (words.drop 61).take 5 = ["הוציאה", "כתב", "מידה", "ונתנה", "לו"] ∧
     (words.drop 71).take 8 = ["אותן", "מצעות", "שהציעה", "לו", "באיסור", "הציעה", "לו", "בהיתר"]) ∧
    (carried w b - portion w b = b) := by
  refine ⟨by decide, ?_⟩
  unfold carried; omega

end Talmud.ThreeSharesAndTheReservedBedding
