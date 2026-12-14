import VerifiedTalmud.Catalog
/-! 16a:6–8. Heights and lengths are in handbreadths. A space one handbreadth high along seven handbreadths makes it a sukka; without such a space it is none. The baraita that calls it a sukka speaks of a hollow of the required size; the mishna that rejects it speaks of one that lacks it, for instance one shorter than seven handbreadths. -/
namespace Talmud.HollowInAGrainStack
open Catalog

def paragraph6 : List String := ["החוטט", "בגדיש:", "אמר", "רב", "הונא", "לא", "שנו", "אלא", "שאין", "שם", "חלל", "טפח", "במשך", "שבעה", "אבל", "יש", "שם", "חלל", "טפח", "במשך", "שבעה", "הרי", "זה", "סוכה"]
def paragraph7 : List String := ["תניא", "נמי", "הכי", "החוטט", "בגדיש", "לעשות", "לו", "סוכה", "הרי", "זה", "סוכה", "והאנן", "תנן", "אינה", "סוכה", "אלא", "לאו", "שמע", "מינה", "כדרב", "הונא", "שמע", "מינה"]
def paragraph8 : List String := ["איכא", "דרמי", "ליה", "מירמא", "תנן", "החוטט", "בגדיש", "לעשות", "לו", "סוכה", "אינה", "סוכה", "והא", "תניא", "הרי", "זו", "סוכה", "אמר", "רב", "הונא", "לא", "קשיא", "כאן", "בשיש", "שם", "חלל", "טפח", "במשך", "שבעה", "כאן", "בשאין", "שם", "חלל", "טפח", "במשך", "שבעה:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev isSukkah (heightHandbreadths lengthHandbreadths : Nat) : Prop := 1 ≤ heightHandbreadths ∧ 7 ≤ lengthHandbreadths

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (l : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 14).take 10 = ["אבל", "יש", "שם", "חלל", "טפח", "במשך", "שבעה", "הרי", "זה", "סוכה"]) ∧
    (isSukkah 1 7 ∧ ¬ isSukkah 0 l) := by
  refine ⟨by decide, ?_⟩
  unfold isSukkah
  omega

theorem consequence (h l : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 69).take 7 = ["כאן", "בשיש", "שם", "חלל", "טפח", "במשך", "שבעה"]) ∧
    (l < 7 → ¬ isSukkah h l) := by
  refine ⟨by decide, ?_⟩
  unfold isSukkah
  omega

end Talmud.HollowInAGrainStack
