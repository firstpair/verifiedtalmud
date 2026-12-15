import VerifiedTalmud.Catalog
/-! 50b:15–16. The first flag marks a Sage of tanna status, the second a baraita that contradicts him. Rav has tanna status and may disagree with a baraita, so his ruling stands. Two thousand cubits from where he stands to the trunk and two thousand from the trunk to his house; the mishna totals four thousand. -/
namespace Talmud.TannaStatusAndTheTreeTrunk
open Catalog

def paragraph15 : List String := ["לימא", "תיהוי", "תיובתיה", "דרב", "רב", "תנא", "הוא", "ופליג:"]
def paragraph16 : List String := ["אמר", "שביתתי", "בעיקרו", "מהלך", "ממקום", "רגליו", "ועד", "עיקרו", "אלפים", "אמה", "ומעיקרו", "לביתו", "אלפים", "אמה", "נמצא", "מהלך", "משחשיכה", "ד'", "אלפים", "אמה:"]

def words : List String := paragraph15 ++ paragraph16
abbrev stands (isTanna contradicted : Bool) : Bool := isTanna || !contradicted
abbrev walk (toTrunk trunkToHome : Nat) : Nat := toTrunk + trunkToHome

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 1 = ["דרב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 4).take 3 = ["רב", "תנא", "הוא"]) ∧
    (stands true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 22).take 3 = ["נמצא", "מהלך", "משחשיכה"]) ∧
    (walk 2000 2000 = 4000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TannaStatusAndTheTreeTrunk
