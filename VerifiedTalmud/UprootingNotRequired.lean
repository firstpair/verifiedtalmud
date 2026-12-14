import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 63a:5–6. The first flag marks an offering that must be uprooted from its first designation. Once the cases are told apart the two rulings no longer conflict. Rabba is taken as Rabba bar Naḥmani. -/
namespace Talmud.UprootingNotRequired
open Catalog

def paragraph5 : List String := ["הכי", "השתא", "התם", "בעי", "עקירה", "האי", "לא", "בעי", "עקירה"]
def paragraph6 : List String := ["רבה", "בר", "שימי", "מתני", "להו", "בדרבה", "וקשיא", "ליה", "דרבה", "אדרבה", "ומשני", "כדשנינן"]

def words : List String := paragraph5 ++ paragraph6
abbrev fitForOtherUse (needsUprooting uprooted : Bool) := !needsUprooting || uprooted
abbrev conflict (sameCase sameRuling : Bool) := sameCase && !sameRuling

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-shimi» then decide ((words.drop 9).take 3 = ["רבה", "בר", "שימי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 14).take 1 = ["בדרבה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbah-b-shimi» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 7 = ["התם", "בעי", "עקירה", "האי", "לא", "בעי", "עקירה"]) ∧
    (fitForOtherUse false u = true ∧ (fitForOtherUse true u = true ↔ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbah-b-shimi» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 15).take 6 = ["וקשיא", "ליה", "דרבה", "אדרבה", "ומשני", "כדשנינן"]) ∧
    (conflict false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.UprootingNotRequired
