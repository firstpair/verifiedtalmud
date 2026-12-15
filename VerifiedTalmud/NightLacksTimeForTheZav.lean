import VerifiedTalmud.Catalog
/-! 8a:12–13. The first flag marks Ḥizkiyya’s view, the second impurity at night. For Ḥizkiyya a nazirite impure by day brings an offering and one impure at night does not; Rabbi Yoḥanan says he brings even at night. Two sightings at night and one by day: on the view that night lacks time only the day sighting counts, so he brings no extra offering. -/
namespace Talmud.NightLacksTimeForTheZav
open Catalog

def paragraph12 : List String := ["והאמר", "חזקיה", "נטמא", "ביום", "מביא", "בלילה", "אין", "מביא", "ור'", "יוחנן", "אמר", "אפי'", "בלילה", "מביא"]
def paragraph13 : List String := ["כי", "קא\"ר", "יוחנן", "ב'", "בלילה", "ואחת", "ביום", "אין", "מביא", "לדברי", "האומר", "מחוסר", "זמן"]

def words : List String := paragraph12 ++ paragraph13
abbrev brings (hizkiyaView atNight : Bool) : Bool := !(hizkiyaView && atNight)
abbrev counted (night day : Nat) (nightLacksTime : Bool) : Nat := if nightLacksTime then day else night + day

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 0).take 2 = ["והאמר", "חזקיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 3 = ["ור'", "יוחנן", "אמר"]) else
  false

theorem textualCase (n h : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["נטמא", "ביום", "מביא", "בלילה", "אין", "מביא"]) ∧
    (brings true true = false ∧ brings false n = true ∧ brings h false = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases h <;> decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 10 = ["ב'", "בלילה", "ואחת", "ביום", "אין", "מביא", "לדברי", "האומר", "מחוסר", "זמן"]) ∧
    (counted 2 1 true = 1 ∧ counted 2 1 false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NightLacksTimeForTheZav
