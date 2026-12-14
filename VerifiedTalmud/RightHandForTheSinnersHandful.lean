import VerifiedTalmud.Catalog
/-! 25a:3–4. The first flag says he burns it by hand, the second that he uses his right hand. Burned by hand it must be the right hand, like the blood of a sin offering; with a vessel the left hand is fit, like a guilt offering. The first flag says the offering is a sinner’s meal offering, the second that the handful is removed with the left hand. Rabbi Shimon is taken to be Rabbi Shimon bar Yoḥai, as plain ר"ש in a tannaitic statement. The verbal analogy teaches that the left hand disqualifies even the sinner’s offering, whose being unadorned makes no difference. -/
namespace Talmud.RightHandForTheSinnersHandful
open Catalog

def paragraph3 : List String := ["בא", "לעובדה", "ביד", "עובדה", "בימין", "כחטאת", "בא", "לעובדה", "בכלי", "עובדה", "בשמאל", "כאשם"]
def paragraph4 : List String := ["לא", "נצרכא", "[אלא]", "לקומץ", "מנחת", "חוטא", "סד\"א", "הואיל", "ואמר", "ר\"ש", "שלא", "יהא", "קרבנו", "מהודר", "כי", "קמץ", "לה", "בשמאל", "נמי", "תיתכשר", "קא", "משמע", "לן:"]

def words : List String := paragraph3 ++ paragraph4
abbrev burnFit (byHand rightHand : Bool) : Bool := !byHand || rightHand
abbrev handfulFit (sinners leftHand : Bool) : Bool := !leftHand

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 19).take 3 = ["הואיל", "ואמר", "ר\"ש"]) else
  false

theorem textualCase (h r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["בא", "לעובדה", "ביד", "עובדה", "בימין", "כחטאת"]) ∧
    (burnFit h r = false ↔ h = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

theorem consequence (s l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 6 = ["לא", "נצרכא", "[אלא]", "לקומץ", "מנחת", "חוטא"]) ∧
    (handfulFit s true = false ∧ handfulFit true l = handfulFit false l) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.RightHandForTheSinnersHandful
