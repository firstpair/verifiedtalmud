import VerifiedTalmud.Catalog
/-! 81a:1. The orphans receive her earnings but are not obligated to bury her; the heirs of her marriage contract are. The first flag says the party inherits her ketuba, the second that it receives her earnings. The widow awaiting levirate marriage: the yavam as her husband’s heir and the heirs of her ketuba are different parties. -/
namespace Talmud.AbayeTwoHeirsShomeretYavam
open Catalog

def words : List String := ["יורשיה", "יורשי", "כתובתה", "חייבין", "בקבורתה", "אמר", "אביי", "אף", "אנן", "נמי", "תנינא", "אלמנה", "ניזונת", "מנכסי", "יתומין", "ומעשה", "ידיה", "שלהן", "ואין", "חייבין", "בקבורתה", "יורשיה", "יורשי", "כתובתה", "חייבין", "בקבורתה", "ואיזוהי", "אלמנה", "שיש", "לה", "שני", "יורשין", "הוי", "אומר", "זו", "שומרת", "יבם"]

abbrev buriesHer (inheritsKetubah getsLabor : Bool) : Bool := inheritsKetubah
abbrev heirs (husbandsHeirs ketubahHeirs : Bool) : Nat := (if husbandsHeirs then 1 else 0) + (if ketubahHeirs then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 5).take 3 = ["אמר", "אביי", "אף"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 15).take 6 = ["ומעשה", "ידיה", "שלהן", "ואין", "חייבין", "בקבורתה"]) ∧
    (buriesHer false true = false ∧ buriesHer true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 32).take 5 = ["הוי", "אומר", "זו", "שומרת", "יבם"]) ∧
    (heirs true true = 2 ∧ heirs true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeTwoHeirsShomeretYavam
