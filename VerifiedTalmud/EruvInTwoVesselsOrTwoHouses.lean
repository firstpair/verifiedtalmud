import VerifiedTalmud.Catalog
/-! 48b:2–3. The first flag marks food placed in two vessels and the second the view of Beit Shammai. The first flag marks that both vessels are in one house and the second that the food is in two vessels. Beit Hillel validate two vessels only in one house. -/
namespace Talmud.EruvInTwoVesselsOrTwoHouses
open Catalog

def paragraph2 : List String := ["כמאן", "כבית", "שמאי", "דתניא", "חמשה", "שגבו", "את", "עירובן", "ונתנוהו", "בשני", "כלים", "בית", "שמאי", "אומרים", "אין", "ערובן", "עירוב", "ובית", "הלל", "אומרים", "עירובן", "עירוב"]
def paragraph3 : List String := ["אפילו", "תימא", "בית", "הלל", "עד", "כאן", "לא", "קאמרי", "בית", "הלל", "התם", "אלא", "בשני", "כלים", "בבית", "אחד", "אבל", "בשני", "בתים", "לא"]

def words : List String := paragraph2 ++ paragraph3
abbrev valid (twoVessels shammai : Bool) := !(twoVessels && shammai)
abbrev hillelValid (oneHouse twoVessels : Bool) := oneHouse || !twoVessels

theorem textualCase (v s : Bool) :
    ((words.drop 11).take 11 = ["בית", "שמאי", "אומרים", "אין", "ערובן", "עירוב", "ובית", "הלל", "אומרים", "עירובן", "עירוב"]) ∧
    (valid v s = false ↔ v = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

theorem consequence (o v : Bool) :
    ((words.drop 33).take 9 = ["אלא", "בשני", "כלים", "בבית", "אחד", "אבל", "בשני", "בתים", "לא"]) ∧
    (hillelValid o v = false ↔ o = false ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases v <;> decide

end Talmud.EruvInTwoVesselsOrTwoHouses
