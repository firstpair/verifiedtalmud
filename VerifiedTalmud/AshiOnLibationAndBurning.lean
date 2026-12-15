import VerifiedTalmud.Catalog
/-! 110a:5–6. The first flag marks derivation within the same rite, the second derivation of outer from inner. Libation is not derived from burning. Burning from burning, even outer from inner. -/
namespace Talmud.AshiOnLibationAndBurning
open Catalog

def paragraph5 : List String := ["רב", "אשי", "אמר", "ניסוך", "מהקטרה", "לא", "ילפי", "רבנן"]
def paragraph6 : List String := ["אף", "על", "גב", "דחוץ", "מחוץ", "לא", "ילפי", "הקטרה", "מהקטרה", "ילפי", "אף", "על", "גב", "דחוץ", "מפנים:"]

def words : List String := paragraph5 ++ paragraph6
abbrev derive (sameRite outerFromInner : Bool) : Bool := sameRite

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 5 = ["ניסוך", "מהקטרה", "לא", "ילפי", "רבנן"]) ∧
    (derive false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 15).take 8 = ["הקטרה", "מהקטרה", "ילפי", "אף", "על", "גב", "דחוץ", "מפנים:"]) ∧
    (derive true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AshiOnLibationAndBurning
