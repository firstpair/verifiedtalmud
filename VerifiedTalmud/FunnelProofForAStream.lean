import VerifiedTalmud.Catalog
/-! 72a:16. The funnel is reused. Assume the residue is the only carrier and the stream its sole possible contact with the first vessel. The condition follows at 72b:1. With another way for the retained wine to touch forbidden wine, the same ban is compatible with a disconnected stream. -/
namespace Talmud.FunnelProofForAStream
open Catalog

def words : List String := ["תנן", "נטל", "את", "המשפך", "ומדד", "לתוך", "צלוחיתו", "של", "עובד", "כוכבים", "וחזר", "ומדד", "לתוך", "צלוחיתו", "של", "ישראל"]

def context72ap14 : List String := ["אמר", "רב", "הונא", "נצוק", "וקטפרס", "ומשקה", "טופח", "חיבור", "לענין", "יין", "נסך"]
def context72bp1 : List String := ["אם", "יש", "בו", "עכבת", "יין", "אסור", "הא", "עכבת", "יין", "במאי", "קא", "מתסרא", "לאו", "בנצוק", "ש\"מ", "נצוק", "חיבור"]
def inferredBan (residue connects otherContact : Bool) := residue && (connects || otherContact)
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context72ap14.drop 0).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (r c : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 4).take 6 = ["ומדד", "לתוך", "צלוחיתו", "של", "עובד", "כוכבים"] ∧
     (words.drop 10).take 6 = ["וחזר", "ומדד", "לתוך", "צלוחיתו", "של", "ישראל"]) ∧
    (((context72bp1.drop 0).take 6 = ["אם", "יש", "בו", "עכבת", "יין", "אסור"]) ∧ (inferredBan r c false = true ↔ r = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 1).take 3 = ["נטל", "את", "המשפך"]) ∧
    (((context72bp1.drop 0).take 6 = ["אם", "יש", "בו", "עכבת", "יין", "אסור"]) ∧ (inferredBan true false true = inferredBan true true false ∧ inferredBan true false true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FunnelProofForAStream
