import VerifiedTalmud.Catalog
/-! 101a:7–8. Wood and frankincense cannot become food; only the affection for holy things gives them the status of food. The first flag is that the item can itself become food; the second that the affection for holy things makes it food. As long as wood is not trimmed into logs it is not susceptible; frankincense likewise until it is consecrated in a service vessel. The first flag is that the wood is trimmed into logs; the second that the item was consecrated in a service vessel. -/
namespace Talmud.WoodAndFrankincenseNotYetFood
open Catalog

def paragraph7 : List String := ["והני", "נמי", "אף", "על", "גב", "דנטמאו", "כטהורים", "דמו", "דעצים", "ולבונה", "לאו", "בני", "אשויי", "אוכלא", "נינהו", "אלא", "חיבת", "הקודש", "משוה", "להו", "אוכלא"]
def paragraph8 : List String := ["דעצים", "כמה", "דלא", "משפי", "להו", "לגזירין", "לא", "מיתכשרי", "לבונה", "נמי", "כמה", "דלא", "קידשה", "בכלי", "שרת", "לא", "מיתכשרה", "כלי", "שרת", "נמי", "הואיל", "ואית", "להו", "טהרה", "במקוה"]

def words : List String := paragraph7 ++ paragraph8
abbrev treatedPure (canBecomeFood holinessMakesFood : Bool) : Bool := !(canBecomeFood || holinessMakesFood)
abbrev woodSusceptible (trimmedToLogs inServiceVessel : Bool) : Bool := trimmedToLogs || inServiceVessel

theorem textualCase (c h : Bool) :
    ((words.drop 8).take 7 = ["דעצים", "ולבונה", "לאו", "בני", "אשויי", "אוכלא", "נינהו"]) ∧
    (treatedPure false false = true ∧ treatedPure true h = false ∧ treatedPure c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases h <;> decide

theorem consequence (v : Bool) :
    ((words.drop 22).take 7 = ["כמה", "דלא", "משפי", "להו", "לגזירין", "לא", "מיתכשרי"]) ∧
    (woodSusceptible false false = false ∧ woodSusceptible true v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.WoodAndFrankincenseNotYetFood
