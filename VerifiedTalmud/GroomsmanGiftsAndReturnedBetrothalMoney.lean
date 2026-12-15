import VerifiedTalmud.Catalog
/-! 144b:12–13. The flags mark that the giver is alive and that the friend received his gifts. He can say “give me my groomsman and I will rejoice with him”, so he repays only to a living giver. The flags mark that the woman (not the man) died and that the local custom is to return it. Shmuel, as Mar Ukva reports through Rav Yosef bar Abba, limits the custom to her death; if the man died nothing is returned. -/
namespace Talmud.GroomsmanGiftsAndReturnedBetrothalMoney
open Catalog

def paragraph12 : List String := ["מכלל", "דאידך", "משלם", "לימא", "תנו", "לי", "שושביני", "ואשמח", "עמו"]
def paragraph13 : List String := ["מי", "לא", "תניא", "מקום", "שנהגו", "להחזיר", "קדושין", "מחזירין", "מקום", "שנהגו", "שלא", "להחזיר", "אין", "מחזירין", "ואמר", "רב", "יוסף", "בר", "אבא", "אמר", "מר", "עוקבא", "אמר", "שמואל", "לא", "שנו", "אלא", "שמתה", "היא", "אבל", "מת", "הוא", "אין", "מחזירין", "מ\"ט", "יכולה", "היא", "שתאמר"]

def words : List String := paragraph12 ++ paragraph13
abbrev mustRepay (giverAlive received : Bool) : Bool := giverAlive && received
abbrev returnByCustom (womanDied customReturn : Bool) : Bool := womanDied && customReturn

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbi-abba» then decide ((words.drop 24).take 4 = ["רב", "יוסף", "בר", "אבא"]) else
  if p = «mar-ukva» then decide ((words.drop 29).take 2 = ["מר", "עוקבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 32).take 1 = ["שמואל"]) else
  false

theorem textualCase (g r : Bool) :
    (inPassage «rebbi-yose-b-rebbi-abba» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 6 = ["לימא", "תנו", "לי", "שושביני", "ואשמח", "עמו"]) ∧
    (mustRepay g r = true ↔ g = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

theorem consequence (w c : Bool) :
    (inPassage «rebbi-yose-b-rebbi-abba» = true ∧
     inPassage «mar-ukva» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 33).take 5 = ["לא", "שנו", "אלא", "שמתה", "היא"]) ∧
    (returnByCustom w c = true ↔ w = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

end Talmud.GroomsmanGiftsAndReturnedBetrothalMoney
