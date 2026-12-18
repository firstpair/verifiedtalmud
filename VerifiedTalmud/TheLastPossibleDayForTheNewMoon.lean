import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20a:3–6. In the proposed flexible calendar explanation, day 31 is the latest possible first day. Only the thirtieth of the two candidate days permits postponement. Special marks Nisan or Tishrei. Compare the stated travel permission with and without the Temple. Only the other months change, motivating the question about the reason for travel. -/
namespace Talmud.TheLastPossibleDayForTheNewMoon
open Catalog

def paragraph3 : List String := ["אלא", "אי", "אמרת", "זמנין", "מלא", "זמנין", "חסר", "אמאי", "מחללינן", "נעבריה", "האידנא", "ונקדשיה", "למחר"]
def paragraph4 : List String := ["אי", "דאקלע", "יום", "שלשים", "בשבת", "ה\"נ", "הכא", "במאי", "עסקינן", "דאקלע", "יום", "שלשים", "ואחד", "בשבת", "דמצוה", "לקדש", "על", "הראייה"]
def paragraph5 : List String := ["מתיב", "רב", "כהנא", "כשהמקדש", "קיים", "מחללין", "אף", "על", "כולן", "מפני", "תקנת", "הקרבן"]
def paragraph6 : List String := ["מדכולהו", "לאו", "משום", "דמצוה", "לקדש", "על", "הראייה", "ניסן", "ותשרי", "נמי", "לאו", "משום", "דמצוה", "לקדש", "על", "הראייה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev canDelay1307 (day : Nat) := day + 1 ≤ 31
abbrev requiresTravel1307 (temple special : Bool) := temple || special

def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 32).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 9).take 4 = ["נעבריה", "האידנא", "ונקדשיה", "למחר"] ∧
     (words.drop 22).take 5 = ["דאקלע", "יום", "שלשים", "ואחד", "בשבת"]) ∧
    (30 ≤ d → d ≤ 31 → (canDelay1307 d ↔ d = 30)) := by
  refine ⟨by decide, ?_⟩
  unfold canDelay1307
  omega

theorem consequence (s : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     (words.drop 34).take 9 = ["כשהמקדש", "קיים", "מחללין", "אף", "על", "כולן", "מפני", "תקנת", "הקרבן"] ∧
     (words.drop 50).take 9 = ["ניסן", "ותשרי", "נמי", "לאו", "משום", "דמצוה", "לקדש", "על", "הראייה"]) ∧
    (requiresTravel1307 true s ≠ requiresTravel1307 false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheLastPossibleDayForTheNewMoon
