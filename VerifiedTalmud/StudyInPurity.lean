import VerifiedTalmud.Catalog
/-! 72b:16–17. The flags record marrying first and then studying. Rabbi Ḥanina, the speaker, is not named because the bare name has several bearers. It testifies for those who studied it; a mere claim adds nothing. -/
namespace Talmud.StudyInPurity
open Catalog

def paragraph16 : List String := ["(תהלים", "יט,", "י)", "יראת", "ה'", "טהורה", "עומדת", "לעד", "אמר", "רבי", "חנינא", "זה", "הלומד", "תורה", "בטהרה", "מאי", "היא", "נושא", "אשה", "ואחר", "כך", "לומד", "תורה"]
def paragraph17 : List String := ["עדות", "ה'", "נאמנה", "אמר", "רבי", "חייא", "בר", "אבא", "נאמנה", "היא", "להעיד", "בלומדיה"]

def words : List String := paragraph16 ++ paragraph17
abbrev inPurity (marriedFirst studies : Bool) := marriedFirst && studies
abbrev attested (studied claimsToHave : Bool) := studied

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 28).take 3 = ["חייא", "בר", "אבא"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 17).take 6 = ["נושא", "אשה", "ואחר", "כך", "לומד", "תורה"]) ∧
    (inPurity m s = true ↔ m = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (s c : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 31).take 4 = ["נאמנה", "היא", "להעיד", "בלומדיה"]) ∧
    (attested s c = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.StudyInPurity
