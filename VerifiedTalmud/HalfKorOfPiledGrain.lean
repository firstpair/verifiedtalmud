import VerifiedTalmud.Catalog
/-! 127a:4. The flags mark grain lying in a pile and the pile reaching the measure Abaye gives. Both are needed for the storeroom status. A letekh is half a kor. Taking the kor as thirty se’ah, the usual reckoning, the pile must hold fifteen se’ah. -/
namespace Talmud.HalfKorOfPiledGrain
open Catalog

def words : List String := ["תנא", "כמה", "שיעור", "תבואה", "צבורה", "לתך", "בעא", "מיניה", "רב", "נחומי", "בר", "זכריה", "מאביי", "שיעור", "תבואה", "צבורה", "בכמה", "אמר", "ליה", "הרי", "אמרו", "שיעור", "תבואה", "צבורה", "לתך"]

abbrev isStore (piled reachesMeasure : Bool) : Bool := piled && reachesMeasure
abbrev letekh (kor : Nat) : Nat := kor / 2

def inPassage (p : Person) : Bool :=
  if p = «rav-nehumi-bar-zekharya» then decide ((words.drop 8).take 4 = ["רב", "נחומי", "בר", "זכריה"]) else
  if p = «abaye» then decide ((words.drop 12).take 2 = ["מאביי", "שיעור"]) else
  false

theorem textualCase (p m : Bool) :
    (inPassage «rav-nehumi-bar-zekharya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 13).take 4 = ["שיעור", "תבואה", "צבורה", "בכמה"]) ∧
    (isStore p m = true ↔ p = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

theorem consequence (k : Nat) :
    (inPassage «rav-nehumi-bar-zekharya» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 19).take 6 = ["הרי", "אמרו", "שיעור", "תבואה", "צבורה", "לתך"]) ∧
    (k = 30 → letekh k = 15) := by
  refine ⟨by decide, ?_⟩
  unfold letekh
  omega

end Talmud.HalfKorOfPiledGrain
