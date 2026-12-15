import VerifiedTalmud.Catalog
/-! 151b:6–7. Compare the two named grounds only. The weekday clause independently covers the moment of death. The same characterization occurs twice before the comparison. The later teaching attributed to Rabban Shimon ben Gamliel is distinct from this anonymous analogy. -/
namespace Talmud.ClosingEyesAndTheDepartingSoul
open Catalog

def paragraph6 : List String := ["מתני׳", "אין", "מעצמין", "את", "המת", "בשבת", "ולא", "בחול", "עם", "יציאת", "נפש", "והמעצים", "עם", "יציאת", "הנפש", "הרי", "זה", "שופך", "דמים:"]
def paragraph7 : List String := ["גמ׳", "תנו", "רבנן", "המעצמו", "עם", "יציאת", "הנפש", "הרי", "זה", "שופך", "דמים", "משל", "לנר", "שכבה", "והולכת", "אדם", "מניח", "אצבעו", "עליה", "מיד", "כבתה", "תניא", "רשב\"ג", "אומר", "הרוצה", "שיתעצמו", "עיניו", "של", "מת", "נופח", "לו", "יין", "בחוטמו", "ונותן", "שמן", "בין", "ריסי", "עיניו", "ואוחז", "בשני", "גודלי", "רגליו", "והן", "מתעצמין", "מאליהן"]

def words : List String := paragraph6 ++ paragraph7
abbrev barred65 (sabbath departing : Bool) := sabbath || departing

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 41).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 1).take 10 = ["אין", "מעצמין", "את", "המת", "בשבת", "ולא", "בחול", "עם", "יציאת", "נפש"]) ∧
    ((barred65 true d ≠ barred65 false d) ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 15).take 4 = ["הרי", "זה", "שופך", "דמים:"] ∧
     (words.drop 26).take 8 = ["הרי", "זה", "שופך", "דמים", "משל", "לנר", "שכבה", "והולכת"]) ∧
    (words.count "שופך" = 2 ∧ words.idxOf "משל" < words.idxOf "לנר" ∧ words.idxOf "לנר" < words.idxOf "רשב\"ג" ∧ words.idxOf "רשב\"ג" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ClosingEyesAndTheDepartingSoul
