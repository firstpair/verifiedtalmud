import VerifiedTalmud.Catalog
/-! 31b:1–5. Model the extra redemption payment in whole units independently of the later sale. Assume resale covers the original redemption price and vary the resale gain and the redemption premium independently. -/
namespace Talmud.AnEarlierPremiumForLaterMarketAccess
open Catalog

def paragraph1 : List String := ["גמ׳", "כל", "פסולי", "המוקדשין", "הנאתן", "להקדש", "אימת", "אילימא", "לאחר", "פדיונו", "הנאתן", "להקדש", "הנאתן", "דבעלים", "הוא"]
def paragraph2 : List String := ["אלא", "לפני", "פדיונו", "נשחטין", "הא", "בעי", "העמדה", "והערכה"]
def paragraph3 : List String := ["הניחא", "למאן", "דאמר", "קדשי", "מזבח", "לא", "היו", "בכלל", "העמדה", "והערכה", "אלא", "למאן", "דאמר", "היו", "בכלל", "העמדה", "והערכה", "מאי", "איכא", "למימר"]
def paragraph4 : List String := ["אלא", "לעולם", "לאחר", "פדיון", "ומאי", "הנאתן", "להקדש", "אדמעיקרא"]
def paragraph5 : List String := ["דכיון", "דשרי", "להו", "מר", "נמכרין", "באיטליז", "ונשחטין", "באיטליז", "ונשקלין", "בליטרא", "טפי", "ופריק", "מעיקרא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev treasury (base premium : Nat) := base + premium
abbrev ownerNet (base premium resale : Nat) := resale - treasury base premium

theorem textualCase (b p : Nat) :
    ((words.drop 43).take 8 = ["אלא", "לעולם", "לאחר", "פדיון", "ומאי", "הנאתן", "להקדש", "אדמעיקרא"] ∧
     (words.drop 61).take 3 = ["טפי", "ופריק", "מעיקרא:"]) ∧
    (treasury b p > treasury b 0 ↔ p > 0) := by
  refine ⟨by decide, ?_⟩
  unfold treasury
  omega

theorem consequence (b p r g : Nat) :
    ((words.drop 12).take 3 = ["הנאתן", "דבעלים", "הוא"] ∧
     (words.drop 61).take 3 = ["טפי", "ופריק", "מעיקרא:"]) ∧
    (b ≤ r → (ownerNet b p (r + g) > ownerNet b 0 r ↔ g > p)) := by
  refine ⟨by decide, ?_⟩
  unfold ownerNet treasury
  omega

end Talmud.AnEarlierPremiumForLaterMarketAccess
