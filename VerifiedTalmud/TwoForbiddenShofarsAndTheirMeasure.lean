import VerifiedTalmud.Catalog
/-! 28a:13. The first coordinate records permission to sound the shofar. Compare prior idolatrous use with the condemned city. The second coordinate records fulfillment. Only the condemned city case loses its required measure here. -/
namespace Talmud.TwoForbiddenShofarsAndTheirMeasure
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "בשופר", "של", "ע\"ז", "לא", "יתקע", "ואם", "תקע", "יצא", "בשופר", "של", "עיר", "הנדחת", "לא", "יתקע", "ואם", "תקע", "לא", "יצא", "מ\"ט", "עיר", "הנדחת", "כתותי", "מיכתת", "שיעוריה"]

abbrev ruling (city : Bool) := (false, !city)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 6).take 5 = ["לא", "יתקע", "ואם", "תקע", "יצא"]) ∧
    ((ruling c).1 = false ∧ (ruling false).2 = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 11).take 10 = ["בשופר", "של", "עיר", "הנדחת", "לא", "יתקע", "ואם", "תקע", "לא", "יצא"] ∧
     (words.drop 24).take 3 = ["כתותי", "מיכתת", "שיעוריה"]) ∧
    ((ruling c).2 = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoForbiddenShofarsAndTheirMeasure
