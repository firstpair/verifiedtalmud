import VerifiedTalmud.Catalog
/-! 10b:7–8. The offspring of a sin offering, its substitute, and a sin offering whose owner died. The flags mark these three cases. A sin offering whose year passed, or that was lost and found blemished, dies if the owner has already atoned with another. The flags mark atonement before it was found and a blemish. -/
namespace Talmud.SinOfferingsLeftToDie
open Catalog

def paragraph7 : List String := ["מתני׳", "ולד", "חטאת", "ותמורת", "חטאת", "וחטאת", "שמתו", "בעליה", "ימותו"]
def paragraph8 : List String := ["ושעיברה", "שנתה", "ושאבדה", "ונמצאת", "בעלת", "מום", "אם", "משכיפרו", "הבעלים", "תמות", "ואינה", "עושה", "תמורה", "ולא", "נהנין", "ולא", "מועלין"]

def words : List String := paragraph7 ++ paragraph8
abbrev dies (offspring substitute ownerDied : Bool) : Bool := offspring || substitute || ownerDied
abbrev lostFoundBlemished (afterAtonement blemished : Bool) : Bool := afterAtonement && blemished

theorem textualCase  :
    ((words.drop 1).take 8 = ["ולד", "חטאת", "ותמורת", "חטאת", "וחטאת", "שמתו", "בעליה", "ימותו"]) ∧
    (dies true false false = true ∧ dies false true false = true ∧ dies false false true = true ∧ dies false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 15).take 4 = ["אם", "משכיפרו", "הבעלים", "תמות"]) ∧
    (lostFoundBlemished true true = true ∧ lostFoundBlemished false true = false ∧ lostFoundBlemished a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SinOfferingsLeftToDie
