import VerifiedTalmud.Catalog
/-! 98b:1–2. Assume only the lower layer is absorbed and either layer makes contact. For sin-offering blood above the saturated layer, only the absorption test gives exemption. -/
namespace Talmud.RavasTwoLayersOnTheGarment
open Catalog

def paragraph1 : List String := ["דם", "חטאת", "למטה", "ודם", "עולה", "למעלה", "טעון", "כיבוס"]
def paragraph2 : List String := ["בעי", "רבא", "דם", "עולה", "למטה", "ודם", "חטאת", "למעלה", "מהו", "משום", "נוגע", "הוא", "והא", "נוגע", "או", "דלמא", "משום", "בלוע", "הוא", "והא", "לא", "בלע", "(הוא)", "הדר", "פשטה", "דאין", "טעונין", "כיבוס"]

def words : List String := paragraph1 ++ paragraph2
abbrev launder (sinBelow sinAbove absorptionRequired : Bool) := sinBelow || (sinAbove && !absorptionRequired)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 1 = ["רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["דם", "חטאת", "למטה", "ודם", "עולה", "למעלה", "טעון", "כיבוס"]) ∧
    (launder true false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 9 = ["בעי", "רבא", "דם", "עולה", "למטה", "ודם", "חטאת", "למעלה", "מהו"] ∧
     (words.drop 31).take 5 = ["הדר", "פשטה", "דאין", "טעונין", "כיבוס"]) ∧
    (launder false true a = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RavasTwoLayersOnTheGarment
