import VerifiedTalmud.Catalog
/-! 65b:1, 65b:2, 65b:3. The school of Rabbi Yishmael begins on the previous side. Isolate the two features whose exclusion is about to be reconsidered. The first stage alone admits neither a smooth forehead nor a tail within the comparison. Record removing a feature as a bar, without asserting that every combination is represented by an actual species. The exact gain consists of smooth foreheads in the still tailless comparison. The third example removes the remaining tail restriction in this two-feature comparison. Common features and the name requirement in the ensuing discussion are distinct tests outside this projection. -/
namespace Talmud.TheThreeLocustExamples
open Catalog

def paragraph1 : List String := ["ציפורת", "כרמים"]
def paragraph2 : List String := ["אין", "לי", "אלא", "הבא", "ואין", "לו", "גבחת", "הבא", "ויש", "לו", "גבחת", "מנין", "ת\"ל", "(ויקרא", "יא,", "כב)", "סלעם", "זה", "ניפול", "למינהו", "להביא", "את", "האושכף"]
def paragraph3 : List String := ["ואין", "לי", "אלא", "הבא", "ואין", "לו", "גבחת", "הבא", "ויש", "לו", "גבחת", "הבא", "ואין", "לו", "זנב", "הבא", "ויש", "לו", "זנב", "מנין", "ת\"ל", "חרגול", "זה", "רשון", "למינהו", "להביא", "את", "הכרספת", "ואת", "השחלנית"]
def context65ap10 : List String := ["דבי", "ר'", "ישמעאל", "תנא", "אלו", "כללי", "כללות", "ואלו", "פרטי", "פרטות", "ארבה", "זה", "גובאי", "למינו", "להביא"]
def context65bp5 : List String := ["אמרת", "הרי", "אתה", "דן", "בנין", "אב", "משלשתן", "לא", "ראי", "ארבה", "כראי", "חרגול", "ולא", "ראי", "חרגול", "כראי", "ארבה", "ולא", "ראי", "שניהם", "כראי", "סלעם", "ולא", "ראי", "סלעם", "כראי", "שניהם", "הצד", "השוה", "שבהן", "שיש", "לו", "ד'", "רגלים", "וארבע", "כנפים", "וקרצולים", "וכנפיו", "חופין", "את", "רובו", "אף", "כל", "שיש", "לו", "ארבע", "רגלים", "וארבע", "כנפים", "וקרצולים", "וכנפיו", "חופין", "את", "רובו"]
def context65bp6 : List String := ["והלא", "הצרצור", "הזה", "יש", "לו", "ארבע", "רגלים", "וד'", "כנפים", "וקרצולים", "וכנפיו", "חופין", "את", "רובו", "יכול", "יהא", "מותר", "ת\"ל", "חגב", "ששמו", "חגב"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

def gate (stage : Nat) (smooth tail : Bool) :=
  (!smooth || decide (1 ≤ stage)) && (!tail || decide (2 ≤ stage))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context65ap10.drop 2).take 1 = ["ישמעאל"]) else
  false

theorem first (s t : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context65ap10.drop 10).take 5 = ["ארבה", "זה", "גובאי", "למינו", "להביא"] ∧
     (words.drop 0).take 2 = ["ציפורת", "כרמים"]) ∧
    (gate 0 s t = true ↔ s = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem second (s t : Bool) :
    ((words.drop 9).take 5 = ["הבא", "ויש", "לו", "גבחת", "מנין"] ∧
     (words.drop 21).take 4 = ["למינהו", "להביא", "את", "האושכף"]) ∧
    (gate 1 s t ≠ gate 0 s t ↔ s = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem third (s t : Bool) :
    ((context65bp5.drop 27).take 3 = ["הצד", "השוה", "שבהן"] ∧
     (context65bp6.drop 17).take 4 = ["ת\"ל", "חגב", "ששמו", "חגב"] ∧
     (words.drop 40).take 5 = ["הבא", "ויש", "לו", "זנב", "מנין"] ∧
     (words.drop 50).take 5 = ["להביא", "את", "הכרספת", "ואת", "השחלנית"]) ∧
    (gate 2 s t = true ∧ (gate 2 s t ≠ gate 1 s t ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.TheThreeLocustExamples
