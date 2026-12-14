import VerifiedTalmud.Catalog
/-! 28a:14–15. Rava: mitzvot were not given for benefit. The first flag marks a vow against benefit from the shofar or the person, the second a blast for the mitzva; only a vowed blast that is not a mitzva is forbidden. In the rainy season the immersion is only the mitzva; in summer the cool water is a benefit. The flags mark the vow and the rainy season. -/
namespace Talmud.VowedFromTheShofarYetBlows
open Catalog

def paragraph14 : List String := ["אמר", "רבא", "המודר", "הנאה", "מחבירו", "מותר", "לתקוע", "לו", "תקיעה", "של", "מצוה", "המודר", "הנאה", "משופר", "מותר", "לתקוע", "בו", "תקיעה", "של", "מצוה"]
def paragraph15 : List String := ["ואמר", "רבא", "המודר", "הנאה", "מחבירו", "מזה", "עליו", "מי", "חטאת", "בימות", "הגשמים", "אבל", "לא", "בימות", "החמה", "המודר", "הנאה", "ממעין", "טובל", "בו", "טבילה", "של", "מצוה", "בימות", "הגשמים", "אבל", "לא", "בימות", "החמה"]

def words : List String := paragraph14 ++ paragraph15
abbrev permitted (vowed mitzvah : Bool) := !vowed || mitzvah
abbrev mayImmerse (vowed rainy : Bool) := !vowed || rainy

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (v m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["מותר", "לתקוע", "לו", "תקיעה", "של", "מצוה"]) ∧
    (permitted v true = true ∧ (permitted v m = false ↔ v = true ∧ m = false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases m <;> decide

theorem consequence (v r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 38).take 11 = ["טובל", "בו", "טבילה", "של", "מצוה", "בימות", "הגשמים", "אבל", "לא", "בימות", "החמה"]) ∧
    (mayImmerse v r = false ↔ v = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases r <;> decide

end Talmud.VowedFromTheShofarYetBlows
