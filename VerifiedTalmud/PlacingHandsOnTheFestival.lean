import VerifiedTalmud.Catalog
/-! 17a:1–2. The flags mark a place on the back and a place near it. Whatever is near the back counts as the back, so the head is treated as the animal itself. The first flag marks Beit Hillel’s view, the second a burnt-offering. Beit Shammai allow peace-offerings, without placing hands, and bar burnt-offerings. -/
namespace Talmud.PlacingHandsOnTheFestival
open Catalog

def paragraph1 : List String := ["רב", "אשי", "אמר", "אפילו", "תימא", "צדדין", "מותרין", "כל", "דבהדי", "גבה", "כגבה", "דמי:"]
def paragraph2 : List String := ["מתני׳", "בית", "שמאי", "אומרים", "מביאין", "שלמים", "ואין", "סומכין", "עליהם", "אבל", "לא", "עולות", "וב\"ה", "אומרים", "מביאין", "שלמים", "ועולות", "וסומכין", "עליהם"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayBring (hillel burnt : Bool) : Bool := hillel || !burnt
abbrev countsAsBack (onBack nearBack : Bool) : Bool := onBack || nearBack

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 4 = ["כל", "דבהדי", "גבה", "כגבה"]) ∧
    (countsAsBack false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 13).take 11 = ["בית", "שמאי", "אומרים", "מביאין", "שלמים", "ואין", "סומכין", "עליהם", "אבל", "לא", "עולות"]) ∧
    (mayBring false b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PlacingHandsOnTheFestival
