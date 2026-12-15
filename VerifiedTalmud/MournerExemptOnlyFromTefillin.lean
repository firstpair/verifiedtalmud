import VerifiedTalmud.Catalog
/-! 11a:10–11. The flags mark that the mitzva is tefillin and that Scripture calls tefillin “splendor”. Only then is the mourner exempt; he is obligated in all other mitzvot. The flags mark that the man is preoccupied and that his preoccupation is with a mitzva. The groom has both; the man whose ship sank is preoccupied with a voluntary matter. -/
namespace Talmud.MournerExemptOnlyFromTefillin
open Catalog

def paragraph10 : List String := ["אי", "משום", "טרדא", "אפילו", "טבעה", "ספינתו", "בים", "נמי", "וכי", "תימא", "ה\"נ", "אלמה", "א\"ר", "אבא", "בר", "זבדא", "אמר", "רב", "אבל", "חייב", "בכל", "המצות", "האמורות", "בתורה", "חוץ", "מן", "התפילין", "שהרי", "נאמר", "בהם", "פאר", "שנאמר", "(יחזקאל", "כד,", "יז)", "פארך", "חבוש", "עליך"]
def paragraph11 : List String := ["התם", "טריד", "טרדא", "דמצוה", "הכא", "טריד", "טרדא", "דרשות"]

def words : List String := paragraph10 ++ paragraph11
abbrev mournerExempt (isTefillin calledSplendor : Bool) : Bool := isTefillin && calledSplendor
abbrev exemptByPreoccupation (preoccupied forMitzva : Bool) : Bool := preoccupied && forMitzva

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 13).take 3 = ["אבא", "בר", "זבדא"]) else
  if p = «rav» then decide ((words.drop 16).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     (words.drop 24).take 7 = ["חוץ", "מן", "התפילין", "שהרי", "נאמר", "בהם", "פאר"]) ∧
    (mournerExempt t s = true ↔ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (p m : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     (words.drop 38).take 8 = ["התם", "טריד", "טרדא", "דמצוה", "הכא", "טריד", "טרדא", "דרשות"]) ∧
    (exemptByPreoccupation p m = true ↔ p = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

end Talmud.MournerExemptOnlyFromTefillin
