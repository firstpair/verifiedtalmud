import VerifiedTalmud.Catalog
/-! 107a:18. Use three logs as the minimum per donation in the cited view. If at least one donation is made, the total above the minimum can all be assigned to one gift. For a positive feasible count, ruling out the next donation bounds the unallocated oil by two whole logs. -/
namespace Talmud.HunaAndTheThreeLogDonation
open Catalog

def words : List String := ["אמר", "ליה", "רב", "הונא", "בריה", "דרב", "נתן", "לרב", "פפא", "ומי", "מצית", "אמרת", "הכי", "והתניא", "קרבן", "מלמד", "שמתנדבין", "שמן", "וכמה", "שלשת", "לוגין", "מאן", "שמעת", "ליה", "דאמר", "שלשת", "לוגין", "רבי", "וקא", "מייתי", "לה", "מקרבן", "אמר", "ליה", "אי", "תניא", "תניא:"]

def possible (amount gifts : Nat) := 0 < gifts ∧ 3*gifts ≤ amount

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 2).take 5 = ["רב", "הונא", "בריה", "דרב", "נתן"]) else
  if p = «rav-pappa» then decide ((words.drop 7).take 2 = ["לרב", "פפא"]) else
  if p = «rabi» then decide ((words.drop 27).take 2 = ["רבי", "וקא"]) else
  false

theorem textualCase (s n : Nat) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 14).take 4 = ["קרבן", "מלמד", "שמתנדבין", "שמן"] ∧
     (words.drop 18).take 3 = ["וכמה", "שלשת", "לוגין"]) ∧
    (possible s (n+1) ↔ ∃ extra : Nat, s = 3*n + (3 + extra)) := by
  refine ⟨by decide, ?_⟩
  unfold possible; constructor
  · intro h; exact ⟨s-(3*n+3), by omega⟩
  · rintro ⟨x,h⟩; omega

theorem consequence (s n : Nat) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 21).take 6 = ["מאן", "שמעת", "ליה", "דאמר", "שלשת", "לוגין"] ∧
     (words.drop 27).take 5 = ["רבי", "וקא", "מייתי", "לה", "מקרבן"]) ∧
    (possible s n → (¬ possible s (n+1) ↔ s - 3*n ≤ 2)) := by
  refine ⟨by decide, ?_⟩
  unfold possible; omega

end Talmud.HunaAndTheThreeLogDonation
