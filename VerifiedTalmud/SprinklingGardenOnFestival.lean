import VerifiedTalmud.Catalog
/-! 6b:7–8. The first tanna allows a field moist before the Festival and forbids a dry one; the Rabbis allow both. The flags mark the Rabbis’ view and a moist field. A garden may be sprinkled on the intermediate days, since the Rabbis permit a dry field though watering only ripens it early; the same holds for a garden. -/
namespace Talmud.SprinklingGardenOnFestival
open Catalog

def paragraph7 : List String := ["ואם", "היתה", "שדה", "מטוננת", "מותר", "ואין", "משקין", "שדה", "גריד", "במועד", "וחכמים", "מתירין", "בזה", "ובזה"]
def paragraph8 : List String := ["אמר", "רבינא", "שמע", "מינה", "האי", "תרביצא", "שרי", "לתרבוצי", "בחולא", "דמועדא", "שדה", "גריד", "מאי", "טעמא", "דאפלא", "משוי", "לה", "חרפא", "ה\"נ", "אפלא", "משוי", "לה", "חרפא"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayWater (rabbisView moistBefore : Bool) : Bool := rabbisView || moistBefore

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 15).take 1 = ["רבינא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 9 = ["ואין", "משקין", "שדה", "גריד", "במועד", "וחכמים", "מתירין", "בזה", "ובזה"]) ∧
    (mayWater false false = false ∧ mayWater false true = true ∧ mayWater true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (g : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 16).take 8 = ["שמע", "מינה", "האי", "תרביצא", "שרי", "לתרבוצי", "בחולא", "דמועדא"]) ∧
    (mayWater true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SprinklingGardenOnFestival
