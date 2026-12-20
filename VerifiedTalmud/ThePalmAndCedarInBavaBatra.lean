import VerifiedTalmud.Catalog
/-! 80b:14–16. In Ḥiyya bar Lulyani’s interpretation record fruitfulness and regrowth as two distinct benefits. The palm supplies the first and the cedar the second. These are features of the comparison in his reading. Use the next paragraph’s distinction among kinds of cedar. A single predicate on kinds can make the sale example negative and the comparison positive exactly when the two kinds differ. -/
namespace Talmud.ThePalmAndCedarInBavaBatra
open Catalog

def paragraph14 : List String := ["בדקלים", "ובארזים", "חופר", "ומשרש", "לפי", "שאין", "גזען", "מחליף", "וארז", "אין", "גזעו", "מחליף", "והא", "דריש", "ר'", "חייא", "בר", "לולייני", "מאי", "דכתיב", "(תהלים", "צב,", "יג)", "צדיק", "כתמר", "יפרח", "כארז", "בלבנון", "ישגה", "אם", "נאמר", "תמר", "למה", "נאמר", "ארז", "ואם", "נאמר", "ארז", "למה", "נאמר", "תמר"]
def paragraph15 : List String := ["אילו", "נאמר", "ארז", "ולא", "נאמר", "תמר", "הייתי", "אומר", "מה", "ארז", "אין", "עושה", "פירות", "אף", "צדיק", "אין", "עושה", "פירות", "לכך", "נאמר", "תמר"]
def paragraph16 : List String := ["ואם", "נאמר", "תמר", "ולא", "נאמר", "ארז", "הייתי", "אומר", "מה", "תמר", "אין", "גזעו", "מחליף", "אף", "צדיק", "אין", "גזעו", "מחליף", "לכך", "נאמר", "ארז"]
def context80bp17 : List String := ["אלא", "הכא", "במאי", "עסקינן", "בשאר", "מיני", "ארזים", "כדרבה", "בר", "רב", "הונא", "דאמר", "רבה", "בר", "רב", "הונא", "אמרי", "בי", "רב", "י'", "מיני", "ארזים", "הן", "שנאמר", "(ישעיהו", "מא,", "יט)", "אתן", "במדבר", "ארז", "שיטה", "והדס", "ועץ", "שמן", "אשים", "וגו'", "ארז", "ארזא", "שיטה", "תורניתא", "הדס", "אסא", "עץ", "שמן", "אפרסמא", "ברוש", "ברתי", "תדהר", "שאגא", "ותאשור", "שורבינא"]
def words : List String := paragraph14 ++ paragraph15 ++ paragraph16

def opening := paragraph14.drop 15
def image (palm cedar : Bool) := (palm,cedar)
def answers := [paragraph15.drop 18, paragraph16.drop 18]
def regrows (kind : Nat) (test : Nat → Bool) := test kind

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hiyya-b-julianus» then decide ((words.drop 15).take 3 = ["חייא", "בר", "לולייני"]) else
  false

theorem eachImageNeeded (p c : Bool) :
    (inPassage «rebbi-hiyya-b-julianus» = true ∧
     (words.drop 15).take 3 = ["חייא", "בר", "לולייני"] ∧
     (words.drop 29).take 12 = ["אם", "נאמר", "תמר", "למה", "נאמר", "ארז", "ואם", "נאמר", "ארז", "למה", "נאמר", "תמר"] ∧
     (words.drop 50).take 12 = ["ארז", "אין", "עושה", "פירות", "אף", "צדיק", "אין", "עושה", "פירות", "לכך", "נאמר", "תמר"] ∧
     (words.drop 71).take 12 = ["תמר", "אין", "גזעו", "מחליף", "אף", "צדיק", "אין", "גזעו", "מחליף", "לכך", "נאמר", "ארז"]) ∧
    (image p c = (true,true) ↔ image p false ≠ (false,false) ∧ image false c ≠ (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

theorem cedarVarieties (sale verse : Nat) :
    (inPassage «rebbi-hiyya-b-julianus» = true ∧
     (context80bp17.drop 4).take 3 = ["בשאר", "מיני", "ארזים"] ∧
     (words.drop 0).take 8 = ["בדקלים", "ובארזים", "חופר", "ומשרש", "לפי", "שאין", "גזען", "מחליף"] ∧
     (words.drop 41).take 6 = ["אילו", "נאמר", "ארז", "ולא", "נאמר", "תמר"] ∧
     (words.drop 62).take 6 = ["ואם", "נאמר", "תמר", "ולא", "נאמר", "ארז"] ∧
     (words.drop 80).take 3 = ["לכך", "נאמר", "ארז"]) ∧
    ((∃ test, regrows sale test = false ∧ regrows verse test = true) ↔ sale ≠ verse) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨f,h,k⟩ rfl
    exact Bool.false_ne_true (h.symm.trans k)
  · intro h
    exact ⟨fun i => decide (i = verse), by simp [regrows,h]⟩

end Talmud.ThePalmAndCedarInBavaBatra
