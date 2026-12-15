import VerifiedTalmud.Catalog
/-! 48b:7–9. First flag: the item is as he described; second: he misled her to her advantage; third: the view of Rabbi Shimon (ר"ש in the mishna, shimon-bar-yochai by the project’s reading of the abbreviation). The first tanna rules she is not betrothed; Rabbi Shimon rules she is when the difference is to her advantage. First flag: the goods are of a different kind than stated; second: the change is to the buyer’s advantage. Either side may retract even when the change is to the buyer’s advantage, since some prefer vinegar and some wine. -/
namespace Talmud.MisledToHerAdvantage
open Catalog

def paragraph7 : List String := ["מתני׳", "התקדשי", "לי", "בכוס", "זה", "של", "יין", "ונמצא", "של", "דבש", "של", "דבש", "ונמצא", "של", "יין", "בדינר", "זה", "של", "כסף", "ונמצא", "של", "זהב", "של", "זהב", "ונמצא", "של", "כסף", "על", "מנת", "שאני", "עשיר", "ונמצא", "עני", "עני", "ונמצא", "עשיר", "אינה", "מקודשת", "ר\"ש", "אומר", "אם", "הטעה", "לשבח", "מקודשת"]
def paragraph8 : List String := ["גמ׳", "ת\"ר", "התקדשי", "לי", "בכוס", "זה", "תני", "חדא", "בו", "ובמה", "שבתוכו", "ותניא", "אידך", "בו", "ולא", "במה", "שבתוכו", "ותניא", "אידך", "במה", "שבתוכו", "ולא", "בו", "ולא", "קשיא", "הא", "במיא", "הא", "בחמרא", "הא", "בציהרא"]
def paragraph9 : List String := ["אם", "הטעה", "לשבח", "הרי", "זו", "מקודשת", "ולית", "ליה", "לר\"ש", "יין", "ונמצא", "חומץ", "חומץ", "ונמצא", "יין", "שניהם", "יכולין", "לחזור", "בהם", "אלמא", "איכא", "דניחא", "ליה", "בחלא", "ואיכא", "דניחא", "ליה", "בחמרא", "הכא", "נמי", "איכא", "ניחא", "ליה", "בכספא", "ולא", "ניחא", "ליה", "בדהבא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev betrothed (asDescribed misledForBetter shimonView : Bool) : Bool := asDescribed || (misledForBetter && shimonView)
abbrev saleVoidable (differentKind better : Bool) : Bool := differentKind

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 38).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 40).take 4 = ["אם", "הטעה", "לשבח", "מקודשת"]) ∧
    (betrothed false true false = false ∧ betrothed false true true = true ∧ betrothed false false s = false ∧ betrothed true m s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 90).take 4 = ["שניהם", "יכולין", "לחזור", "בהם"]) ∧
    (saleVoidable true true = true ∧ saleVoidable true false = true ∧ saleVoidable false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.MisledToHerAdvantage
