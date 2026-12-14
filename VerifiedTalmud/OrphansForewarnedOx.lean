import VerifiedTalmud.Catalog
/-! 39a:8–9. The flags mark an ox that was made forewarned and a steward appointed in whose presence it was warned. The first flag selects Rabbi Yoḥanan rather than Rabbi Yosei bar Ḥanina; the second marks a forewarned ox. -/
namespace Talmud.OrphansForewarnedOx
open Catalog

def paragraph8 : List String := ["אמר", "רבא", "הכי", "קתני", "ואם", "הוחזקו", "נגחנין", "מעמידין", "להם", "אפוטרופוס", "ומעידין", "להן", "בפני", "אפוטרופוס", "ומשוינן", "להו", "מועד", "דכי", "הדר", "ונגח", "לשלם", "מעלייה"]
def paragraph9 : List String := ["מעליית", "מאן", "רבי", "יוחנן", "אמר", "מעליית", "יתומין", "רבי", "יוסי", "בר", "חנינא", "אמר", "מעליית", "אפוטרופוס"]

def words : List String := paragraph8 ++ paragraph9
abbrev paysFull (forewarned stewardAppointed : Bool) : Bool := forewarned && stewardAppointed
abbrev fromOrphans (yochananView forewarned : Bool) : Bool := yochananView && forewarned

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 25).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 30).take 1 = ["יוסי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 14).take 8 = ["ומשוינן", "להו", "מועד", "דכי", "הדר", "ונגח", "לשלם", "מעלייה"]) ∧
    (paysFull true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (y : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 24).take 12 = ["רבי", "יוחנן", "אמר", "מעליית", "יתומין", "רבי", "יוסי", "בר", "חנינא", "אמר", "מעליית", "אפוטרופוס"]) ∧
    (fromOrphans y true = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.OrphansForewarnedOx
