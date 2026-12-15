import VerifiedTalmud.Catalog
/-! 104a:1–2. The first flag marks that he admitted the robbery himself, the second that he knows whom he robbed; with both the money can be returned, and the victim is as if he said “let it stay with you”. The first flag marks a false oath, which needs atonement, the second that the victim is known; then leaving it as a deposit does not suffice, and it must reach the owner. -/
namespace Talmud.RobberWhoAdmitted
open Catalog

def paragraph1 : List String := ["שכבר", "הודה", "מפי", "עצמו"]
def paragraph2 : List String := ["אלא", "אמר", "רבא", "שאני", "מתני'", "דכיון", "דידע", "למאן", "גזליה", "ואודי", "ליה", "כיון", "דאפשר", "לאהדורי", "ממונא", "למריה", "הוה", "ליה", "כמאן", "דאמר", "ליה", "יהיו", "לי", "בידך", "הלכך", "נשבע", "אע\"ג", "דקאמר", "ליה", "יהיו", "לי", "בידך", "כיון", "דבעי", "כפרה", "לא", "סגי", "עד", "דמטי", "לידיה", "הא", "לא", "אישתבע", "הוי", "גביה", "פקדון", "עד", "דאתי", "ושקיל", "ליה:"]

def words : List String := paragraph1 ++ paragraph2
abbrev heldAsDeposit (admitted knowsVictim : Bool) := admitted && knowsVictim
abbrev mustReachOwner (falseOath knowsVictim : Bool) := falseOath && knowsVictim

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 3 = ["אלא", "אמר", "רבא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["שכבר", "הודה", "מפי", "עצמו"]) ∧
    (heldAsDeposit true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 36).take 8 = ["כיון", "דבעי", "כפרה", "לא", "סגי", "עד", "דמטי", "לידיה"]) ∧
    (mustReachOwner true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.RobberWhoAdmitted
