import VerifiedTalmud.Catalog
/-! 24a:7. Under Abaye’s explanation, an accidental glimpse followed by a deliberate unsuccessful search may have been a cloud. The objection motivates distinguishing a failed recheck from simply ceasing to watch. The latter alone does not trigger this specific objection. -/
namespace Talmud.MoonAndTheDeliberateRecheck
open Catalog

def words : List String := ["ת\"ר", "ראינוהו", "ושוב", "לא", "ראינוהו", "אין", "מעידין", "עליו", "כל", "הכי", "חזו", "לה", "ואזלי"]

def context24ap8 : List String := ["אמר", "אביי", "ה\"ק", "ראינוהו", "מאלינו", "ושבנו", "לראותו", "מדעתנו", "ולא", "ראינוהו", "אין", "מעידין", "עליו", "מאי", "טעמא", "אימור", "כוביתא", "דעיבא", "בעלמא", "הוא", "דחזי:"]
def rejected (chance lookedAgain foundAgain : Bool) := chance && lookedAgain && !foundAgain
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context24ap8.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 7 = ["ראינוהו", "ושוב", "לא", "ראינוהו", "אין", "מעידין", "עליו"]) ∧
    (((context24ap8.drop 3).take 7 = ["ראינוהו", "מאלינו", "ושבנו", "לראותו", "מדעתנו", "ולא", "ראינוהו"]) ∧ (rejected true true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (chance again : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 5 = ["כל", "הכי", "חזו", "לה", "ואזלי"]) ∧
    (((context24ap8.drop 3).take 7 = ["ראינוהו", "מאלינו", "ושבנו", "לראותו", "מדעתנו", "ולא", "ראינוהו"]) ∧ (rejected chance false again = false ∧ (rejected chance true again = true ↔ chance = true ∧ again = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases chance <;> cases again <;> decide

end Talmud.MoonAndTheDeliberateRecheck
