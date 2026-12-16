import VerifiedTalmud.Catalog
/-! 17b:12–13. Record obligations to recite Shema and the Amida, in that order. The unburied relative’s exemption covers both independently of position. Restrict the comparison to needed bearers and their replacements. Only Shema changes when comparing those ahead with those behind. -/
namespace Talmud.BeforeAndAfterTheBier
open Catalog

def paragraph12 : List String := ["מתני׳", "מי", "שמתו", "מוטל", "לפניו", "פטור", "מק\"ש", "ומן", "התפלה", "ומן", "התפילין", "ומכל", "מצות", "האמורות", "בתורה"]
def paragraph13 : List String := ["נושאי", "המטה", "וחלופיהן", "וחלופי", "חלופיהן", "את", "שלפני", "המטה", "ואת", "שלאחר", "המטה", "את", "שלפני", "המטה", "צורך", "בהם", "פטורים", "ואת", "שלאחר", "המטה", "צורך", "בהם", "חייבין", "ואלו", "ואלו", "פטורים", "מן", "התפלה"]

def words : List String := paragraph12 ++ paragraph13
abbrev duties144 (bereaved beforeBier : Bool) := ((!bereaved && !beforeBier), false)

theorem textualCase (b : Bool) :
    ((words.drop 1).take 8 = ["מי", "שמתו", "מוטל", "לפניו", "פטור", "מק\"ש", "ומן", "התפלה"] ∧
     (words.drop 15).take 5 = ["נושאי", "המטה", "וחלופיהן", "וחלופי", "חלופיהן"]) ∧
    (duties144 true b = (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 26).take 6 = ["את", "שלפני", "המטה", "צורך", "בהם", "פטורים"] ∧
     (words.drop 32).take 6 = ["ואת", "שלאחר", "המטה", "צורך", "בהם", "חייבין"] ∧
     (words.drop 38).take 5 = ["ואלו", "ואלו", "פטורים", "מן", "התפלה"]) ∧
    ((duties144 false b).1 ≠ (duties144 false (!b)).1 ∧ (duties144 false b).2 = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BeforeAndAfterTheBier
