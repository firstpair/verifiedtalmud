import VerifiedTalmud.Catalog
/-! 11b:15–16. The first flag marks replacing as against removing; the second marks the House of Hillel. A hinge on the side is forbidden by all, a hinge in the middle is disputed, and no hinge at all is permitted by all. -/
namespace Talmud.ShuttersAndHinges
open Catalog

def paragraph15 : List String := ["מתניתין", "דלא", "כי", "האי", "תנא", "דתניא", "אמר", "רבי", "שמעון", "בן", "אלעזר", "מודים", "בית", "שמאי", "ובית", "הלל", "שמסלקין", "את", "התריסין", "ביום", "טוב", "לא", "נחלקו", "אלא", "להחזיר", "שבית", "שמאי", "אומרים", "אין", "מחזירין", "ובית", "הלל", "אומרים", "אף", "מחזירין", "במה", "דברים", "אמורים", "בשיש", "להן", "ציר", "אבל", "אין", "להן", "ציר", "דברי", "הכל", "מותר"]
def paragraph16 : List String := ["והתניא", "במה", "דברים", "אמורים", "בשאין", "להן", "ציר", "אבל", "יש", "להן", "ציר", "דברי", "הכל", "אסור", "אמר", "אביי", "בשיש", "להן", "ציר", "מן", "הצד", "דברי", "הכל", "אסור", "אין", "להן", "ציר", "כל", "עיקר", "דברי", "הכל", "מותר", "כי", "פליגי", "בשיש", "להן", "ציר", "באמצע"]

def words : List String := paragraph15 ++ paragraph16
abbrev allowed (replacing hillel : Bool) := !replacing || hillel
abbrev allAgreePermitted (sideHinge middleHinge : Bool) := !sideHinge && !middleHinge

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 7).take 4 = ["רבי", "שמעון", "בן", "אלעזר"]) else
  if p = «abaye» then decide ((words.drop 62).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (r h : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 10 = ["מודים", "בית", "שמאי", "ובית", "הלל", "שמסלקין", "את", "התריסין", "ביום", "טוב"] ∧
     (words.drop 21).take 4 = ["לא", "נחלקו", "אלא", "להחזיר"]) ∧
    (allowed r h = false ↔ r = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases h <;> decide

theorem consequence (s m : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 72).take 8 = ["אין", "להן", "ציר", "כל", "עיקר", "דברי", "הכל", "מותר"] ∧
     (words.drop 80).take 6 = ["כי", "פליגי", "בשיש", "להן", "ציר", "באמצע"]) ∧
    (allAgreePermitted s m = true ↔ s = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.ShuttersAndHinges
