import VerifiedTalmud.Catalog
/-! 24a:12–14. Model the path to the outside portion. Both the vessel and water links must be present for the proposed extension. Give the reversed order an independent permission flag to preserve the conditional follow-up question. Assume both links present. -/
namespace Talmud.JoiningByVesselThenWater
open Catalog

def paragraph12 : List String := ["בעי", "רבי", "ירמיה", "צירוף", "כלי", "וחיבור", "מים", "מהו"]
def paragraph13 : List String := ["כי", "תנן", "כלי", "מצרף", "מה", "שבתוכו", "לקדש", "ה\"מ", "דגואי", "אבל", "דבראי", "לא", "או", "דילמא", "כיון", "דמחבר", "מחבר"]
def paragraph14 : List String := ["ואם", "תימצי", "לומר", "כיון", "דמחבר", "מחבר", "חיבור", "מים", "וצירוף", "כלי", "ונגע", "טבול", "יום", "מבחוץ", "מהו"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev spreads (allow vessel water : Bool) := allow && vessel && water

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase (v w : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 8 = ["בעי", "רבי", "ירמיה", "צירוף", "כלי", "וחיבור", "מים", "מהו"] ∧
     (words.drop 15).take 10 = ["ה\"מ", "דגואי", "אבל", "דבראי", "לא", "או", "דילמא", "כיון", "דמחבר", "מחבר"]) ∧
    (spreads true v w ≠ spreads false v w ↔ v = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases w <;> decide

theorem consequence (inward : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 25).take 6 = ["ואם", "תימצי", "לומר", "כיון", "דמחבר", "מחבר"] ∧
     (words.drop 31).take 9 = ["חיבור", "מים", "וצירוף", "כלי", "ונגע", "טבול", "יום", "מבחוץ", "מהו"]) ∧
    (spreads true true true = true ∧ spreads inward true true = inward) := by
  refine ⟨by decide, ?_⟩
  cases inward <;> decide

end Talmud.JoiningByVesselThenWater
