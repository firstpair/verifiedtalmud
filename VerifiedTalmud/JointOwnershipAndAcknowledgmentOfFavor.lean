import VerifiedTalmud.Catalog
/-! 51b:17. Favor records the Mishnah’s category of benefit with acknowledgment. Hold the facility fixed. In the second clause track whether worship has already occurred. -/
namespace Talmud.JointOwnershipAndAcknowledgmentOfFavor
open Catalog

def words : List String := ["מתני׳", "עבודת", "כוכבים", "שהיה", "לה", "גינה", "או", "מרחץ", "נהנין", "מהן", "שלא", "בטובה", "ואין", "נהנין", "מהן", "בטובה", "היה", "שלה", "ושל", "אחרים", "נהנין", "מהן", "בין", "בטובה", "ובין", "שלא", "בטובה", "עבודת", "כוכבים", "של", "עובד", "כוכבים", "אסורה", "מיד", "ושל", "ישראל", "אין", "אסורה", "עד", "שתיעבד:"]

abbrev useAllowed (joint favor : Bool) := joint || !favor
abbrev prohibited (israel served : Bool) := !israel || served

theorem textualCase (f : Bool) :
    ((words.drop 8).take 8 = ["נהנין", "מהן", "שלא", "בטובה", "ואין", "נהנין", "מהן", "בטובה"] ∧
     (words.drop 16).take 11 = ["היה", "שלה", "ושל", "אחרים", "נהנין", "מהן", "בין", "בטובה", "ובין", "שלא", "בטובה"]) ∧
    (useAllowed true f ≠ useAllowed false f ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    ((words.drop 27).take 13 = ["עבודת", "כוכבים", "של", "עובד", "כוכבים", "אסורה", "מיד", "ושל", "ישראל", "אין", "אסורה", "עד", "שתיעבד:"]) ∧
    (prohibited true s ≠ prohibited false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.JointOwnershipAndAcknowledgmentOfFavor
