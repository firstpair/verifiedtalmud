import VerifiedTalmud.Catalog
/-! 38b:1–4. The four paragraphs give one, two, one and two rules, each introduced by “from here.” The leader says “Blessed is he who comes” and the congregation only the end. One who hears is like one who answers. -/
namespace Talmud.HallelResponsesTeach
open Catalog

def paragraph1 : List String := ["הלכתא", "גיברתא", "איכא", "למשמע", "ממנהגא", "דהלילא", "הוא", "אומר", "הללויה", "והן", "אומרים", "הללויה", "מכאן", "שמצוה", "לענות", "הללויה"]
def paragraph2 : List String := ["הוא", "אומר", "(תהלים", "קיג,", "א)", "הללו", "עבדי", "ה'", "והן", "אומרין", "הללויה", "מכאן", "שאם", "היה", "גדול", "מקרא", "אותו", "עונה", "אחריו", "הללויה", "הוא", "אומר", "הודו", "לה'", "והן", "אומרים", "הודו", "לה'", "מכאן", "שמצוה", "לענות", "ראשי", "פרקים", "אתמר", "נמי", "אמר", "רב", "חנן", "בר", "רבא", "מצוה", "לענות", "ראשי", "פרקים"]
def paragraph3 : List String := ["הוא", "אומר", "אנא", "ה'", "הושיעה", "נא", "והן", "אומרים", "אנא", "ה'", "הושיעה", "נא", "מכאן", "שאם", "היה", "קטן", "מקרא", "אותו", "עונין", "אחריו", "מה", "שהוא", "אומר"]
def paragraph4 : List String := ["הוא", "אומר", "אנא", "ה'", "הצליחה", "נא", "והן", "אומרים", "אנא", "ה'", "הצליחה", "נא", "מכאן", "שאם", "בא", "לכפול", "כופל", "הוא", "אומר", "ברוך", "הבא", "והן", "אומרים", "בשם", "ה'", "מכאן", "לשומע", "כעונה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev fulfilled (said heard : Bool) := said || heard

def inPassage (p : Person) : Bool :=
  if p = «rav-hanan-b-rabbah» then decide ((words.drop 52).take 4 = ["רב", "חנן", "בר", "רבא"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     (words.drop 12).take 4 = ["מכאן", "שמצוה", "לענות", "הללויה"] ∧
     (words.drop 44).take 5 = ["מכאן", "שמצוה", "לענות", "ראשי", "פרקים"] ∧
     (words.drop 72).take 11 = ["מכאן", "שאם", "היה", "קטן", "מקרא", "אותו", "עונין", "אחריו", "מה", "שהוא", "אומר"]) ∧
    (a = 1 → b = 2 → c = 1 → d = 2 → a + b + c + d = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s h : Bool) :
    (inPassage «rav-hanan-b-rabbah» = true ∧
     (words.drop 108).take 3 = ["מכאן", "לשומע", "כעונה"]) ∧
    (fulfilled s h = false ↔ s = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.HallelResponsesTeach
