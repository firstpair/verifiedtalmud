import VerifiedTalmud.Catalog
/-! 145a:6–7. The flag records a local custom to return it. Record the positions assigned in this explanation of the dispute, for the case in which she died. -/
namespace Talmud.BetrothalGiftAfterDeath
open Catalog

def paragraph6 : List String := ["ואתא", "רבי", "יהודה", "הנשיא", "למימר", "באמת", "אמרו", "בין", "מת", "הוא", "ובין", "מתה", "היא", "מקום", "שנהגו", "להחזיר", "מחזירין", "מקום", "שנהגו", "שלא", "להחזיר", "אין", "מחזירין", "ולא", "מציא", "אמרה", "תנו", "לי", "בעלי", "ואשמח", "עמו"]
def paragraph7 : List String := ["לא", "דכולי", "עלמא", "יכולה", "שתאמר", "תנו", "לי", "בעלי", "ואשמח", "עמו", "ודמית", "הוא", "כ\"ע", "לא", "פליגי", "כי", "פליגי", "שמתה", "היא", "והכא", "בקדושין", "לטיבועין", "ניתנו", "קא", "מיפלגי", "רבי", "נתן", "סבר", "קדושין", "לאו", "לטיבועין", "ניתנו", "ור'", "יהודה", "הנשיא", "סבר", "קדושין", "לטיבועין", "ניתנו"]

def words : List String := paragraph6 ++ paragraph7
abbrev returned (custom : Bool) := custom
abbrev forfeit (p : Person) : Option Bool := if p = «rabbi-natan-habavli» then some false else if p = «rabi» then some true else none

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 2 = ["יהודה", "הנשיא"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 57).take 1 = ["נתן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 13).take 10 = ["מקום", "שנהגו", "להחזיר", "מחזירין", "מקום", "שנהגו", "שלא", "להחזיר", "אין", "מחזירין"]) ∧
    (returned c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 56).take 7 = ["רבי", "נתן", "סבר", "קדושין", "לאו", "לטיבועין", "ניתנו"] ∧
     (words.drop 66).take 4 = ["סבר", "קדושין", "לטיבועין", "ניתנו"]) ∧
    (forfeit «rabbi-natan-habavli» = some false ∧ forfeit «rabi» = some true ∧ forfeit «rabbi-natan-habavli» ≠ forfeit «rabi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothalGiftAfterDeath
