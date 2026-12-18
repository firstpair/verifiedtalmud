import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 29a:7–8. The flags mark the Rabbis’ view and an explicit dedication to the priests. The Rabbis derive from the superfluous wording that unspecified dedications go to the priests; Rabbi Yehuda ben Beteira does not read the words so, and on his view only an explicit dedication goes to them.  He holds like Rabbi Yishmael: a dedication takes effect both on offerings of the most sacred order and on those of lesser sanctity; only where neither is present does the model give no effect on an offering. -/
namespace Talmud.DedicationTakesEffectOnOfferings
open Catalog

def paragraph7 : List String := ["ואידך", "מחרם", "החרם", "ואידך", "חרם", "החרם", "לא", "משמע", "ליה"]
def paragraph8 : List String := ["ורבי", "יהודה", "בן", "בתירא", "דחל", "על", "קדשי", "קדשים", "ועל", "קדשים", "קלים", "מנא", "ליה", "סבר", "ליה", "כרבי", "ישמעאל:"]

def words : List String := paragraph7 ++ paragraph8
abbrev heremToPriests (rabbisView explicitPriests : Bool) : Bool := rabbisView || explicitPriests
abbrev takesOnOfferings (mostSacred lesserSanctity : Bool) : Bool := mostSacred || lesserSanctity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 24).take 2 = ["כרבי", "ישמעאל:"]) else
  false


def participant (p : Person) : Bool :=
  if p = «yehuda-ben-beteira-unspecified» then decide ((paragraph8.drop 0).take 4 = ["ורבי", "יהודה", "בן", "בתירא"]) else
  false

theorem textualCase (e : Bool) :
    (participant «yehuda-ben-beteira-unspecified» = true) ∧
    ((inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 5 = ["חרם", "החרם", "לא", "משמע", "ליה"]) ∧
    (heremToPriests true e = true ∧ heremToPriests false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (l m : Bool) :
    (participant «yehuda-ben-beteira-unspecified» = true) ∧
    ((inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 7 = ["דחל", "על", "קדשי", "קדשים", "ועל", "קדשים", "קלים"]) ∧
    (takesOnOfferings true l = true ∧ takesOnOfferings m true = true ∧ takesOnOfferings false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> cases m <;> decide

end Talmud.DedicationTakesEffectOnOfferings
