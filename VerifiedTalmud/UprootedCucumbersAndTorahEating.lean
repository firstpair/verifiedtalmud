import VerifiedTalmud.Catalog
/-! 93a:12–13. The flags mark that the cucumbers were uprooted and that their blossom was removed. While the blossom remains, their work for tithes is not complete. The flags mark work on attached produce and work at the stage of completion. The mishna allows eating by Torah law for attached produce only at completion, implying others eat by local custom only. -/
namespace Talmud.UprootedCucumbersAndTorahEating
open Catalog

def paragraph12 : List String := ["אמר", "רב", "שימי", "בר", "אשי", "בעקורין", "שנו", "עקורין", "והלא", "נגמרה", "מלאכתן", "למעשר", "שלא", "ניטל", "פיקס", "שלהם"]
def paragraph13 : List String := ["אמר", "רב", "אשי", "כוותיה", "דשמואל", "מסתברא", "דתנן", "ואלו", "אוכלין", "מן", "התורה", "העושה", "במחובר", "לקרקע", "בשעת", "גמר", "מלאכה", "ובתלוש", "כו'", "מכלל", "דאיכא", "דלא", "קא", "אכיל", "מן", "התורה", "אלא", "מהלכות", "מדינה"]

def words : List String := paragraph12 ++ paragraph13
abbrev mayEat (uprooted blossomRemoved : Bool) : Bool := uprooted && !blossomRemoved
abbrev eatsByTorah (attached completionStage : Bool) : Bool := !attached || completionStage

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 0).take 5 = ["אמר", "רב", "שימי", "בר", "אשי"]) else
  if p = «rav-ashi» then decide ((words.drop 16).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 19).take 2 = ["כוותיה", "דשמואל"]) else
  false

theorem textualCase (u b : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 4 = ["שלא", "ניטל", "פיקס", "שלהם"]) ∧
    (mayEat u b = true ↔ u = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases b <;> decide

theorem consequence (a c : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 6 = ["העושה", "במחובר", "לקרקע", "בשעת", "גמר", "מלאכה"]) ∧
    (eatsByTorah a c = false ↔ a = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.UprootedCucumbersAndTorahEating
