import VerifiedTalmud.Catalog
/-! 98b:13–14. The flags say whether he moves objects and whether he urinates. No. -/
namespace Talmud.StandingInOneDomain
open Catalog

def paragraph13 : List String := ["מתני׳", "עומד", "אדם", "ברשות", "היחיד", "ומטלטל", "ברשות", "הרבים", "ברשות", "הרבים", "ומטלטל", "ברה\"י", "ובלבד", "שלא", "יוציא", "חוץ", "מארבע", "אמות:"]
def paragraph14 : List String := ["לא", "יעמוד", "אדם", "ברשות", "היחיד", "וישתין", "ברה\"ר", "ברה\"ר", "וישתין", "ברה\"י", "וכן", "לא", "ירוק"]

def words : List String := paragraph13 ++ paragraph14
abbrev permitted3336 (move urinate : Bool) : Bool := move && !urinate

theorem textualCase  :
    ((words.drop 1).take 7 = ["עומד", "אדם", "ברשות", "היחיד", "ומטלטל", "ברשות", "הרבים"]) ∧
    (permitted3336 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 7 = ["לא", "יעמוד", "אדם", "ברשות", "היחיד", "וישתין", "ברה\"ר"]) ∧
    (permitted3336 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StandingInOneDomain
