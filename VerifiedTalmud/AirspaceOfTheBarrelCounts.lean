import VerifiedTalmud.Catalog
/-! 25b:10–11. The flags mark the airspace of a vessel counting as the vessel and the water passing over the hand. The mishna disqualifies such water, which works only if the air above the barrel counts as the barrel. The flags mark a weak trickle straight into the vessel and a stream that passes to the barrel. The mishna’s words “so that the water passes to the barrel” describe a stream, so the inference stands even if a trickle were possible. -/
namespace Talmud.AirspaceOfTheBarrelCounts
open Catalog

def paragraph10 : List String := ["אמר", "רבי", "חייא", "אמר", "רבי", "יוחנן", "זאת", "אומרת", "אויר", "כלי", "ככלי", "דמי"]
def paragraph11 : List String := ["א\"ל", "רבי", "זירא", "לרבי", "חייא", "בר", "אבא", "ודילמא", "בשותת", "א\"ל", "תרדא", "כדי", "שיעברו", "מים", "לחבית", "תנן"]

def words : List String := paragraph10 ++ paragraph11
abbrev waterDisqualified (airIsVessel passedOverHand : Bool) : Bool := airIsVessel && passedOverHand
abbrev proofStands (weakFlowOnly streamToBarrel : Bool) : Bool := !weakFlowOnly || streamToBarrel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 4 = ["אמר", "רבי", "יוחנן", "זאת"]) else
  if p = «rav-zera» then decide ((words.drop 13).take 3 = ["רבי", "זירא", "לרבי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 15).take 4 = ["לרבי", "חייא", "בר", "אבא"]) else
  false

theorem textualCase (a h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 6).take 6 = ["זאת", "אומרת", "אויר", "כלי", "ככלי", "דמי"]) ∧
    (waterDisqualified a h = true ↔ a = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 19).take 2 = ["ודילמא", "בשותת"] ∧
     (words.drop 23).take 5 = ["כדי", "שיעברו", "מים", "לחבית", "תנן"]) ∧
    (proofStands w true = true ∧ (proofStands w false = true ↔ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AirspaceOfTheBarrelCounts
