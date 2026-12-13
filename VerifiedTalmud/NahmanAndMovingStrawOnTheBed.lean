import VerifiedTalmud.Catalog
/-! 141a:6. In the cited bed case the body can move the straw in any case. It matters that the hand was not used precisely when none of the three exceptions applies. If either use as feed or the presence of a pillow already qualifies the straw, adding a sheet makes no difference. -/
namespace Talmud.NahmanAndMovingStrawOnTheBed
open Catalog

def words : List String := ["אמר", "רב", "אדא", "בר", "אבא", "אמרי", "בי", "רב", "תנינא", "דלא", "כרב", "נחמן", "הקש", "שע\"ג", "המטה", "לא", "ינענעו", "בידו", "אבל", "מנענעו", "בגופו", "ואם", "היה", "מאכל", "בהמה", "או", "שהיה", "עליו", "כר", "או", "סדין", "מנענעו", "בידו", "ש\"מ", "טלטול", "מן", "הצד", "לא", "שמיה", "טלטול", "ש\"מ"]

def movable (byBody feed pillow sheet : Bool) := byBody || feed || pillow || sheet

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 10).take 2 = ["כרב", "נחמן"]) else
  false

theorem textualCase (f p s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 15).take 3 = ["לא", "ינענעו", "בידו"] ∧
     (words.drop 18).take 3 = ["אבל", "מנענעו", "בגופו"] ∧
     (words.drop 23).take 2 = ["מאכל", "בהמה"] ∧
     (words.drop 28).take 3 = ["כר", "או", "סדין"]) ∧
    (movable true f p s ≠ movable false f p s ↔ f = false ∧ p = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> cases s <;> decide

theorem consequence (f p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 25).take 6 = ["או", "שהיה", "עליו", "כר", "או", "סדין"] ∧
     (words.drop 31).take 2 = ["מנענעו", "בידו"]) ∧
    (movable false f p true ≠ movable false f p false ↔ f = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases p <;> decide

end Talmud.NahmanAndMovingStrawOnTheBed
