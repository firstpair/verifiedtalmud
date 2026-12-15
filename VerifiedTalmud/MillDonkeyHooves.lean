import VerifiedTalmud.Catalog
/-! 10b:1–2. The view stated first excludes the donkey that turns the millstones. The first flag marks a mill donkey, the second whether one follows Rav Yehuda; on the first view the mill donkey is excluded. Rav Yehuda permits trimming the hooves of the mill donkey, along with setting and building mills, a mill channel and a stable. The plain רבא in parentheses is a textual variant and is left unnamed. -/
namespace Talmud.MillDonkeyHooves
open Catalog

def paragraph1 : List String := ["אבל", "חמרא", "דריחיא", "לא"]
def paragraph2 : List String := ["רב", "יהודה", "שרי", "למישקל", "טופריה", "לחמרא", "דריחיא", "ולאוקומי", "ריחיא", "ולמיבני", "ריחיא", "ולמיבני", "אמת", "ריחיא", "ולמיבני", "אוריא", "(רבא)", "שרא", "לסרוקי", "סוסיא", "ולמיבני", "אקרפיטא", "ולמיבני", "איצטבא"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayTrim (millDonkey ravYehudaRule : Bool) : Bool := !millDonkey || ravYehudaRule

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 3 = ["רב", "יהודה", "שרי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 4 = ["אבל", "חמרא", "דריחיא", "לא"]) ∧
    (mayTrim true false = false ∧ mayTrim false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 5 = ["שרי", "למישקל", "טופריה", "לחמרא", "דריחיא"]) ∧
    (mayTrim m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MillDonkeyHooves
