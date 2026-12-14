import VerifiedTalmud.Catalog
/-! 56b:5. Count the gizzard, the heart and the liver once each. The flags record whether the gizzard, the heart or the liver turned green. The hen was sent by Rabbi Yehoshua ben Levi, whose name is abbreviated in the text. -/
namespace Talmud.GreenInTheInnards
open Catalog

def words : List String := ["ריב\"ל", "הויא", "ליה", "ההיא", "תרנגולת", "שדריה", "לקמיה", "דר'", "אלעזר", "הקפר", "בריבי", "א\"ל", "ירוקין", "הוו", "ואכשרה", "והאנן", "תנן", "ירוקין", "פסולין", "לא", "אמרו", "ירוקין", "פסולין", "אלא", "בקורקבן", "בלב", "ובכבד", "תניא", "נמי", "הכי", "באלו", "בני", "מעיים", "אמרו", "בקורקבן", "בלב", "ובכבד"]

abbrev greenUnfit (gizzard heart liver : Bool) := gizzard || heart || liver

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-hakappar» then decide ((words.drop 8).take 2 = ["אלעזר", "הקפר"]) else
  false

theorem textualCase (g h l : Nat) :
    (inPassage «rabbi-elazar-hakappar» = true ∧
     (words.drop 30).take 7 = ["באלו", "בני", "מעיים", "אמרו", "בקורקבן", "בלב", "ובכבד"]) ∧
    (g = 1 → h = 1 → l = 1 → g + h + l = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (g h l : Bool) :
    (inPassage «rabbi-elazar-hakappar» = true ∧
     (words.drop 19).take 8 = ["לא", "אמרו", "ירוקין", "פסולין", "אלא", "בקורקבן", "בלב", "ובכבד"]) ∧
    (greenUnfit g h l = false ↔ g = false ∧ h = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases h <;> cases l <;> decide

end Talmud.GreenInTheInnards
