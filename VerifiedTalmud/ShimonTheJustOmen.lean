import VerifiedTalmud.Catalog
/-! 109b:10–11. The flags record the white garments of the elder and his leaving together with Shimon HaTzaddik. The final year lacks both. Both features of the earlier years are needed in this model. The report does not say which of them carried the meaning. -/
namespace Talmud.ShimonTheJustOmen
open Catalog

def paragraph10 : List String := ["תניא", "כמאן", "דאמר", "בית", "חוניו", "לאו", "עבודת", "כוכבים", "הוא", "דתניא", "אותה", "שנה", "שמת", "שמעון", "הצדיק", "אמר", "להן", "שנה", "זו", "הוא", "מת", "אמרו", "לו", "מנין", "אתה", "יודע"]
def paragraph11 : List String := ["אמר", "להן", "כל", "יום", "הכפורים", "נזדמן", "לי", "זקן", "אחד", "לבוש", "לבנים", "ונתעטף", "לבנים", "ונכנס", "עמי", "ויצא", "עמי", "שנה", "זו", "נזדמן", "לי", "זקן", "אחד", "לבוש", "שחורים", "ונתעטף", "שחורים", "ונכנס", "עמי", "ולא", "יצא", "עמי"]

def words : List String := paragraph10 ++ paragraph11
abbrev omen (white exited : Bool) := white && exited

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatzaddik» then decide ((words.drop 13).take 2 = ["שמעון", "הצדיק"]) else
  false

theorem textualCase  :
    (inPassage «shimon-hatzaddik» = true ∧
     (words.drop 10).take 11 = ["אותה", "שנה", "שמת", "שמעון", "הצדיק", "אמר", "להן", "שנה", "זו", "הוא", "מת"]) ∧
    (omen false false = false ∧ omen true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w e : Bool) :
    (inPassage «shimon-hatzaddik» = true ∧
     (words.drop 35).take 8 = ["לבוש", "לבנים", "ונתעטף", "לבנים", "ונכנס", "עמי", "ויצא", "עמי"] ∧
     (words.drop 49).take 9 = ["לבוש", "שחורים", "ונתעטף", "שחורים", "ונכנס", "עמי", "ולא", "יצא", "עמי"]) ∧
    (omen w e = true ↔ w = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> decide

end Talmud.ShimonTheJustOmen
