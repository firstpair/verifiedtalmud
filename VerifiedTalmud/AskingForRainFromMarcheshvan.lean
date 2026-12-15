import VerifiedTalmud.Catalog
/-! 28a:15. The flag marks Rabban Gamliel’s view; ר"ג is Rabban Gamliel of the mishna. The first view says the third of Marcheshvan. Sukkot ends on the twenty-second of Tishrei, a month of thirty days; fifteen days later is the seventh of Marcheshvan, so the last pilgrim can reach the Euphrates. -/
namespace Talmud.AskingForRainFromMarcheshvan
open Catalog

def words : List String := ["ורמינהו", "בשלשה", "במרחשון", "שואלין", "את", "הגשמים", "ר\"ג", "אומר", "בז'", "בו", "(שהוא)", "ט\"ו", "יום", "אחר", "החג", "כדי", "שיגיע", "אחרון", "שבא\"י", "לנהר", "פרת"]

abbrev startDay (followsGamliel : Bool) : Nat := if followsGamliel then 7 else 3

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 6).take 2 = ["ר\"ג", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 1).take 5 = ["בשלשה", "במרחשון", "שואלין", "את", "הגשמים"]) ∧
    (startDay false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 11).take 4 = ["ט\"ו", "יום", "אחר", "החג"]) ∧
    (startDay true = 22 + 15 - 30) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AskingForRainFromMarcheshvan
