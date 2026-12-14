import VerifiedTalmud.Catalog
/-! 52b:9–10. The aim reported in Rabbi Shimon ben Yoḥai’s name is that a father should give his daughter as much as his son. The Gemara asks how the Sages could arrange that a daughter in effect inherits. -/
namespace Talmud.DaughterLikeSon
open Catalog

def paragraph9 : List String := ["גמ׳", "אמר", "רבי", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחאי", "מפני", "מה", "התקינו", "כתובת", "בנין", "דכרין", "כדי", "שיקפוץ", "אדם", "ויכתוב", "לבתו", "כבנו"]
def paragraph10 : List String := ["ומי", "איכא", "מידי", "דרחמנא", "אמר", "ברא", "לירות", "ברתא", "לא", "תירות", "ואתו", "רבנן", "ומתקני", "דתירות", "ברתא"]

def words : List String := paragraph9 ++ paragraph10
abbrev inheritsByTorah (isSon : Bool) := isSon

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 3 = ["שמעון", "בן", "יוחאי"]) else
  false

theorem textualCase (dowry sonShare : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 6 = ["כדי", "שיקפוץ", "אדם", "ויכתוב", "לבתו", "כבנו"]) ∧
    (dowry = sonShare → dowry ≤ sonShare ∧ sonShare ≤ dowry) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 26).take 5 = ["ברא", "לירות", "ברתא", "לא", "תירות"]) ∧
    (inheritsByTorah s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DaughterLikeSon
