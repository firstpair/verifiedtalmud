import VerifiedTalmud.Catalog
/-! 16a:5–7. The first flag marks a woman who later saw blood and the second the view that fixed cycles are Torah law. Rav Naḥman cites Huna in the name of Rav. If she is concerned only when she saw, cycles are rabbinic; were they Torah law she would be concerned regardless. -/
namespace Talmud.FixedCycleConcern
open Catalog

def paragraph5 : List String := ["בעו", "מיניה", "מרב", "נחמן", "וסתות", "דאורייתא", "או", "דרבנן"]
def paragraph6 : List String := ["אמר", "להו", "מדאמר", "הונא", "חברין", "משמיה", "דרב", "אשה", "שיש", "לה", "וסת", "והגיע", "שעת", "וסתה", "ולא", "בדקה", "ולבסוף", "ראתה", "חוששת", "לוסתה", "וחוששת", "לראייתה", "אלמא", "וסתות", "דאורייתא"]
def paragraph7 : List String := ["איכא", "דאמרי", "הכי", "קא\"ל", "טעמא", "דראתה", "הא", "לא", "ראתה", "אין", "חוששין", "אלמא", "וסתות", "דרבנן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev concerned (saw biblical : Bool) := saw || biblical

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 1 = ["נחמן"]) else
  if p = «rav-huna» then decide ((words.drop 11).take 1 = ["הונא"]) else
  if p = «rav» then decide ((words.drop 14).take 1 = ["דרב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 8 = ["ולא", "בדקה", "ולבסוף", "ראתה", "חוששת", "לוסתה", "וחוששת", "לראייתה"]) ∧
    (concerned true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 37).take 7 = ["טעמא", "דראתה", "הא", "לא", "ראתה", "אין", "חוששין"]) ∧
    (concerned false b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FixedCycleConcern
