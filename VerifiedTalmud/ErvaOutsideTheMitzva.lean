import VerifiedTalmud.Catalog
/-! 8b:2–3. The first flag records that there is no levirate mitzva; the second that the verse’s “in her lifetime” excludes the case. Without that exclusion, the forbidden relative would be permitted where there is no mitzva. The verse “in her lifetime” forbids her as long as her sister lives, wherever she is. -/
namespace Talmud.ErvaOutsideTheMitzva
open Catalog

def paragraph2 : List String := ["א\"ל", "רמי", "בר", "חמא", "לרבא", "אימא", "ערוה", "גופיה", "שלא", "במקום", "מצוה", "תישתרי", "ולאו", "קל", "וחומר", "הוא", "במקום", "מצוה", "אסירא", "שלא", "במקום", "מצוה", "שריא"]
def paragraph3 : List String := ["אמר", "ליה", "צרה", "תוכיח", "דבמקום", "מצוה", "אסירא", "ושלא", "במקום", "מצוה", "שריא", "אמר", "ליה", "עליך", "אמר", "קרא", "בחייה", "כל", "שבחייה"]

def words : List String := paragraph2 ++ paragraph3
abbrev ervaPermitted (outsideMitzva excludedByLifetime : Bool) := outsideMitzva && !excludedByLifetime

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["א\"ל", "רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((words.drop 4).take 2 = ["לרבא", "אימא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["ערוה", "גופיה", "שלא", "במקום", "מצוה", "תישתרי"]) ∧
    (ervaPermitted o false = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 3 = ["בחייה", "כל", "שבחייה"]) ∧
    (ervaPermitted o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ErvaOutsideTheMitzva
