import VerifiedTalmud.Catalog
/-! 7a:8–10. The flag says the wall endangers passersby; act 0 is building and act 1 is demolishing. Rav Ḥisda: a dangerous wall may be demolished and rebuilt, an ordinary garden wall only built. Rav Ashi says the mishna’s ruling for the Sabbatical Year shows it speaks of a garden wall, as Rav Ḥisda said. The function maps the supporter to the one supported. -/
namespace Talmud.BuildWithoutDemolishing
open Catalog

def paragraph8 : List String := ["אמר", "לך", "רב", "חסדא", "התם", "סותר", "ובונה", "הכא", "בונה", "ולא", "סותר"]
def paragraph9 : List String := ["התם", "נמי", "ליסתור", "ולא", "ליבני", "א\"כ", "מימנע", "ולא", "סותר"]
def paragraph10 : List String := ["אמר", "רב", "אשי", "מתניתין", "נמי", "דיקא", "דקתני", "ובשביעית", "בונה", "כדרכו"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev permitted (danger : Bool) (act : Nat) : Bool := act == 0 || danger
abbrev supports (p : Person) : Option Person := if p = «rav-ashi» then some «rav-chisda» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 2 = ["רב", "חסדא"]) else
  if p = «rav-ashi» then decide ((words.drop 21).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 7 = ["התם", "סותר", "ובונה", "הכא", "בונה", "ולא", "סותר"]) ∧
    (permitted d 1 = d ∧ permitted d 0 = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 20).take 6 = ["אמר", "רב", "אשי", "מתניתין", "נמי", "דיקא"]) ∧
    (supports «rav-ashi» = some «rav-chisda» ∧ supports «rav-chisda» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuildWithoutDemolishing
