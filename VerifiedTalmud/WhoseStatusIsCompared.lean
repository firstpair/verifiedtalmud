import VerifiedTalmud.Catalog
/-! 70b:9–14. In the discussion of Rabbi Elazar’s analogy keep the person’s own qualification in both tests. Restrict the additional household condition to the Paschal offering. The last objection rules out retaining the household restriction while dropping the person’s own. Here the continuation contrasts Paschal participation with tithes. Vary only the change of religious allegiance stated there, holding the other qualifications fixed. -/
namespace Talmud.WhoseStatusIsCompared
open Catalog

def paragraph9 : List String := ["אי", "מה", "פסח", "מילת", "זכריו", "ועבדיו", "מעכבת", "אף", "תרומה", "מילת", "זכריו", "ועבדיו", "מעכבת"]
def paragraph10 : List String := ["אמר", "קרא", "(שמות", "יב,", "מד)", "ומלתה", "אותו", "אז", "יאכל", "בו", "מילת", "זכריו", "ועבדיו", "מעכבת", "בו", "מלאכול", "בפסח", "ואין", "מילת", "זכריו", "ועבדיו", "מעכבת", "בתרומה"]
def paragraph11 : List String := ["אי", "הכי", "אימא", "(שמות", "יב,", "מח)", "כל", "ערל", "לא", "יאכל", "בו", "בו", "אינו", "אוכל", "אבל", "אוכל", "הוא", "בתרומה", "הא", "כתיב", "תושב", "ושכיר"]
def paragraph12 : List String := ["ומה", "ראית", "מסתברא", "ערלות", "דגופיה", "הוה", "ליה", "לרבויי", "שכן", "מעשה", "בגופו", "וענוש", "כרת", "אדרבה", "מילת", "זכריו", "ועבדיו", "הוה", "ליה", "לרבויי", "שכן", "ישנה", "בכל", "שעה"]
def paragraph13 : List String := ["הנך", "נפישן", "ואב\"א", "בלא", "[הנך]", "נפישן", "נמי", "לא", "מצית", "אמרת", "מי", "איכא", "מידי", "דערלות", "דגופיה", "לא", "מעכבא", "ביה", "ערלות", "דאחריני", "מעכבא", "ביה"]
def paragraph14 : List String := ["השתא", "דאמרת", "בו", "לדרשה", "הוא", "דאתא", "(שמות", "יב,", "מג)", "כל", "בן", "נכר", "לא", "יאכל", "בו", "למה", "לי", "בו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
def context70bp2 : List String := ["ואכתי", "מופנה", "מצד", "אחד", "הוא", "ושמעינן", "ליה", "לר'", "אלעזר", "דאמר", "מופנה", "מצד", "אחד", "למדין", "ומשיבין"]
def context71ap1 : List String := ["המרת", "דת", "פוסלת", "ואין", "המרת", "דת", "פוסלת", "במעשר"]
def eligible (paschal selfReady dependentsReady : Bool) :=
  selfReady && (!paschal || dependentsReady)
def excluded (paschal changed : Bool) := paschal && changed
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((context70bp2.drop 7).take 2 = ["לר'", "אלעזר"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 7).take 6 = ["אף", "תרומה", "מילת", "זכריו", "ועבדיו", "מעכבת"] ∧
     (words.drop 30).take 6 = ["ואין", "מילת", "זכריו", "ועבדיו", "מעכבת", "בתרומה"] ∧
     (words.drop 54).take 4 = ["הא", "כתיב", "תושב", "ושכיר"] ∧
     (words.drop 66).take 3 = ["שכן", "מעשה", "בגופו"] ∧
     (words.drop 100).take 4 = ["ערלות", "דאחריני", "מעכבא", "ביה"]) ∧
    (eligible true s d ≠ eligible false s d ↔ s = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (a : Bool) :
    ((words.drop 113).take 6 = ["כל", "בן", "נכר", "לא", "יאכל", "בו"] ∧
     (words.drop 119).take 3 = ["למה", "לי", "בו"]) ∧
    (((context71ap1.drop 0).take 8 = ["המרת", "דת", "פוסלת", "ואין", "המרת", "דת", "פוסלת", "במעשר"]) ∧ (excluded true a ≠ excluded false a ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WhoseStatusIsCompared
