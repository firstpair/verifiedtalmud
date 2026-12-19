import VerifiedTalmud.Catalog
/-! 46a:2. Restrict to the cited age and blemish disqualifications. The red cow lacks this age restriction yet a blemish bars it. The heifer of the broken neck is age-restricted. Read “in it” as limiting this blemish condition to the red cow. The two grounds give opposite classifications, so severity on one is not monotone in the other. -/
namespace Talmud.TheHeiferAndTheBlemishInference
open Catalog

def words : List String := ["גמ׳", "ויהא", "מום", "פוסל", "בעגלה", "מקל", "וחומר", "ומה", "פרה", "שאין", "השנים", "פוסלות", "בה", "מום", "פוסל", "בה", "עגלה", "ששנים", "פוסלות", "בה", "אינו", "דין", "שיהא", "מום", "פוסל", "בה", "שאני", "התם", "דאמר", "קרא", "אשר", "אין", "בה", "מום", "בה", "מום", "פוסל", "ואין", "מום", "פוסל", "בעגלה"]

inductive Rite where
  | red | brokenNeck
  deriving DecidableEq
def ageLimit (r : Rite) := r == .brokenNeck
def blemish (r : Rite) := r == .red

theorem textualCase  :
    ((words.drop 7).take 9 = ["ומה", "פרה", "שאין", "השנים", "פוסלות", "בה", "מום", "פוסל", "בה"] ∧
     (words.drop 16).take 4 = ["עגלה", "ששנים", "פוסלות", "בה"]) ∧
    (ageLimit .red = false ∧ blemish .red = true ∧ ageLimit .brokenNeck = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Rite) :
    ((words.drop 30).take 11 = ["אשר", "אין", "בה", "מום", "בה", "מום", "פוסל", "ואין", "מום", "פוסל", "בעגלה"]) ∧
    (ageLimit r = true ↔ blemish r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheHeiferAndTheBlemishInference
