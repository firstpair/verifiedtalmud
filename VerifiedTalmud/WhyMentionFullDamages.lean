import VerifiedTalmud.Catalog
/-! 3a:8. Let d count units in half of an exactly divisible loss. Retaining the full rate next to the half rate gives a distinct sum precisely away from zero even where jurisdiction agrees. Compare half, full and double payment numerically while leaving the classification of the half payment open. For a positive loss both adjacent comparisons survive the objection from the monetary view. -/
namespace Talmud.WhyMentionFullDamages
open Catalog

def words : List String := ["נזק", "וחצי", "נזק", "וכו':", "נזק", "היינו", "חבלות", "משום", "דקא", "בעי", "למיתנא", "חצי", "נזק", "תני", "נמי", "נזק", "שלם"]
def context3ap9 : List String := ["חצי", "נזק", "נמי", "היינו", "חבלות", "תנא", "ממונא", "וקתני", "קנסא"]
def context3ap10 : List String := ["הניחא", "למאן", "דאמר", "פלגא", "ניזקא", "קנסא", "אלא", "למאן", "דאמר", "פלגא", "ניזקא", "ממונא", "מאי", "איכא", "למימר"]
def context3ap11 : List String := ["אלא", "איידי", "דקא", "בעי", "למיתנא", "תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה", "דממון"]


def award (parts halfLoss : Nat) := parts * halfLoss

theorem pairedRates (d : Nat) :
    ((words.drop 7).take 10 = ["משום", "דקא", "בעי", "למיתנא", "חצי", "נזק", "תני", "נמי", "נזק", "שלם"]) ∧
    (award 2 d - award 1 d = d ∧ (award 1 d ≠ award 2 d ↔ 0 < d)) := by
  refine ⟨by decide, ?_⟩
  simp [award] <;> omega

theorem alternativeContrast (d : Nat) :
    ((context3ap9.drop 5).take 4 = ["תנא", "ממונא", "וקתני", "קנסא"] ∧
     (context3ap10.drop 7).take 5 = ["למאן", "דאמר", "פלגא", "ניזקא", "ממונא"] ∧
     (context3ap11.drop 5).take 5 = ["תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה"] ∧
     (words.drop 4).take 3 = ["נזק", "היינו", "חבלות"]) ∧
    (0 < d → award 1 d < award 2 d ∧ award 2 d < 2*award 2 d) := by
  refine ⟨by decide, ?_⟩
  simp [award] <;> omega

end Talmud.WhyMentionFullDamages
