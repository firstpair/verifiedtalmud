import VerifiedTalmud.Catalog
/-! 5a:13–14. Lengths are in whole cubits. Take six handbreadths to the cubit. Four handbreadths already make an alley for him. -/
namespace Talmud.ProtrudingSidePost
open Catalog

def paragraph13 : List String := ["אמר", "אביי", "מנא", "אמינא", "לה", "דאמר", "רמי", "בר", "חמא", "אמר", "רב", "הונא", "לחי", "הבולט", "מדופנו", "של", "מבוי", "פחות", "מארבע", "אמות", "נידון", "משום", "לחי", "ואינו", "צריך", "לחי", "אחר", "להתירו", "ד'", "אמות", "נידון", "משום", "מבוי", "וצריך", "לחי", "אחר", "להתירו"]
def paragraph14 : List String := ["ורב", "יוסף", "לאפוקי", "מתורת", "לחי", "עד", "דאיכא", "ארבע", "אמות", "למיהוי", "מבוי", "אפי'", "בארבעה", "טפחים", "נמי", "הוי", "מבוי:"]

def words : List String := paragraph13 ++ paragraph14
abbrev asSidePost (cubits : Nat) : Bool := decide (cubits < 4)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 3 = ["אמר", "אביי", "מנא"]) else
  if p = «rami-b-hama» then decide ((words.drop 6).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-huna» then decide ((words.drop 9).take 3 = ["אמר", "רב", "הונא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 37).take 2 = ["ורב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 17).take 6 = ["פחות", "מארבע", "אמות", "נידון", "משום", "לחי"]) ∧
    (asSidePost 3 = true ∧ asSidePost 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (cubit : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rami-b-hama» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 46).take 2 = ["למיהוי", "מבוי"]) ∧
    (cubit = 6 → 4 < 4 * cubit) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ProtrudingSidePost
