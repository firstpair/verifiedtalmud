import VerifiedTalmud.Catalog
/-! 123b:4–6. The flags mark hide beyond the handhold and impurity by Torah law. Beyond the handhold it is pure, and no decree is made. With impurity by Torah law we would indeed decree; the case is rabbinic impurity. -/
namespace Talmud.SkinningForARug
open Catalog

def paragraph4 : List String := ["תא", "שמע", "המפשיט", "בבהמה", "ובחיה", "בטמאה", "ובטהורה", "בדקה", "ובגסה", "לשטיח", "כדי", "אחיזה"]
def paragraph5 : List String := ["הא", "יתר", "מכדי", "אחיזה", "טהור", "אמאי", "ליגזר", "דילמא", "לא", "אתי", "למעבד", "אלא", "כדי", "אחיזה", "וקא", "נגע", "בטומאה", "וקא", "מטהרינן", "ליה"]
def paragraph6 : List String := ["אי", "בטומאה", "דאורייתא", "הכי", "נמי", "הכא", "במאי", "עסקינן", "בטומאה", "דרבנן"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev impureByDecree (beyondHandhold torahLevel : Bool) : Bool := !beyondHandhold || torahLevel

theorem textualCase (t : Bool) :
    ((words.drop 12).take 5 = ["הא", "יתר", "מכדי", "אחיזה", "טהור"]) ∧
    (impureByDecree true false = false ∧ impureByDecree false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (b : Bool) :
    ((words.drop 32).take 5 = ["אי", "בטומאה", "דאורייתא", "הכי", "נמי"]) ∧
    (impureByDecree b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SkinningForARug
