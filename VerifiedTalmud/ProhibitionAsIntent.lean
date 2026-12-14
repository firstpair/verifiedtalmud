import VerifiedTalmud.Catalog
/-! 10a:6–8. The first flag says someone intended it as food, the second that its prohibition counts as intent. The Sages said before Rav Sheshet that its prohibition serves as its intent. A kosher bird’s carcass, though forbidden, needs intent; if prohibition counted as intent, it would not. The Gemara assigns that view to Rabbi Shimon. -/
namespace Talmud.ProhibitionAsIntent
open Catalog

def paragraph6 : List String := ["וטעמא", "מאי", "מטמאי", "רבנן", "אמרוה", "רבנן", "קמיה", "דרב", "ששת", "הואיל", "ואיסורו", "חישובו"]
def paragraph7 : List String := ["ולרבנן", "מי", "אמר", "הואיל", "ואיסורו", "חישובו", "והא", "תנן", "שלשה", "עשר", "דברים", "אמרו", "בנבלת", "עוף", "טהור", "וזו", "אחת", "מהן", "צריכה", "מחשבה", "ואינה", "צריכה", "הכשר"]
def paragraph8 : List String := ["ואי", "איסורו", "חישובו", "למה", "לי", "מחשבה", "הא", "מני", "רבי", "שמעון", "היא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev susceptible (intended prohibitionCounts : Bool) : Bool := intended || prohibitionCounts

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 6).take 3 = ["קמיה", "דרב", "ששת"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 42).take 4 = ["מני", "רבי", "שמעון", "היא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 3 = ["הואיל", "ואיסורו", "חישובו"]) ∧
    (susceptible false true = true ∧ susceptible true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 7 = ["שלשה", "עשר", "דברים", "אמרו", "בנבלת", "עוף", "טהור"]) ∧
    (susceptible false false = false ∧ susceptible true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProhibitionAsIntent
