import VerifiedTalmud.Catalog
/-! 21b:16–17. The Rabbis require immersion; Rabbi Yehuda exempts the zav, who could not become pure by immersion from the outset. The first flag is fitness for immersion from the outset; the second Rabbi Yehuda’s view. No: Rabbi Yehuda exempts only the zav; one who merely had an emission was fit for immersion from the outset and must immerse. -/
namespace Talmud.ZavWhoSawAnEmission
open Catalog

def paragraph16 : List String := ["תנן", "זב", "שראה", "קרי", "ונדה", "שפלטה", "שכבת", "זרע", "המשמשת", "וראתה", "דם", "צריכין", "טבילה", "ורבי", "יהודה", "פוטר"]
def paragraph17 : List String := ["עד", "כאן", "לא", "פטר", "רבי", "יהודה", "אלא", "בזב", "שראה", "קרי", "דמעיקרא", "לאו", "בר", "טבילה", "הוא", "אבל", "בעל", "קרי", "גרידא", "מחייב"]

def words : List String := paragraph16 ++ paragraph17
abbrev mustImmerse (fitFromOutset yehudaView : Bool) := !yehudaView || fitFromOutset

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 3 = ["ורבי", "יהודה", "פוטר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 15 = ["זב", "שראה", "קרי", "ונדה", "שפלטה", "שכבת", "זרע", "המשמשת", "וראתה", "דם", "צריכין", "טבילה", "ורבי", "יהודה", "פוטר"]) ∧
    (mustImmerse false true = false ∧ mustImmerse f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 5 = ["אבל", "בעל", "קרי", "גרידא", "מחייב"]) ∧
    (mustImmerse true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.ZavWhoSawAnEmission
