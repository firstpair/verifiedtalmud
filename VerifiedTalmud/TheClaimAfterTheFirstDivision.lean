import VerifiedTalmud.Catalog
/-! 37b:18–20. The sons demand proof of brotherhood. The claimant now points to the earlier half received by their father as the alternative basis of his claim. This models his argument only. Under either proposed descent he claims at least the smaller of a brother’s share and the half previously taken. -/
namespace Talmud.TheClaimAfterTheFirstDivision
open Catalog

def paragraph18 : List String := ["אלא", "אי", "דמיא", "למתני'", "[להא]", "דמיא", "לספק", "ובני", "יבם", "שבאו", "לחלוק", "בנכסי", "יבם", "גופיה", "דהתם", "אמרי", "ליה", "אייתי", "ראיה", "דאחונא", "את", "ושקול"]
def paragraph19 : List String := ["ספק", "ובני", "יבם", "שבאו", "לחלוק", "בנכסי", "יבם", "לבתר", "דפלג", "יבם", "בנכסי", "מיתנא"]
def paragraph20 : List String := ["בני", "יבם", "אמרי", "אייתי", "ראיה", "דאחונא", "את", "ושקול", "אמר", "להו", "ספק", "מה", "נפשייכו", "אי", "אחוכון", "אנא", "הבו", "לי", "מנתא", "בהדייכו", "ואי", "בר", "מיתנא", "אנא", "הבו", "לי", "פלגא", "דפלג", "אבוכון", "בהדאי"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev claim219 (brother : Bool) (share priorHalf : Nat) := if brother then share else priorHalf

theorem textualCase  :
    ((words.drop 17).take 5 = ["אייתי", "ראיה", "דאחונא", "את", "ושקול"] ∧
     (words.drop 29).take 5 = ["לבתר", "דפלג", "יבם", "בנכסי", "מיתנא"]) ∧
    (∀ a b, claim219 true a b = a ∧ claim219 false a b = b) := by
  refine ⟨by decide, ?_⟩
  intro a b; exact ⟨rfl,rfl⟩

theorem consequence (a b : Nat) :
    ((words.drop 47).take 17 = ["אי", "אחוכון", "אנא", "הבו", "לי", "מנתא", "בהדייכו", "ואי", "בר", "מיתנא", "אנא", "הבו", "לי", "פלגא", "דפלג", "אבוכון", "בהדאי"]) ∧
    (min a b ≤ claim219 true a b ∧ min a b ≤ claim219 false a b) := by
  refine ⟨by decide, ?_⟩
  simp [claim219] <;> omega

end Talmud.TheClaimAfterTheFirstDivision
