import VerifiedTalmud.Catalog
/-! 8b:11–12. The first flag marks flanks laid with their forbidden fat on other meat, the second a membrane between the fat and the meat. The fat melts and the meat absorbs it. The flags are as above. When the flanks lie in the usual way, a membrane separates the fat from the meat below it. -/
namespace Talmud.FlanksOnTopOfMeat
open Catalog

def paragraph11 : List String := ["אמר", "אמימר", "משמיה", "דרב", "פפא", "לא", "ליסחוף", "איניש", "כפלי", "עילוי", "בישרא", "דדאיב", "תרבא", "ובלע", "בישרא"]
def paragraph12 : List String := ["אי", "הכי", "כי", "תריצי", "נמי", "דאיב", "תרבא", "ובלע", "בשרא", "קרמא", "מפסיק", "מתתאי", "אי", "הכי"]

def words : List String := paragraph11 ++ paragraph12
abbrev fatAbsorbed (flanksOnTop membraneBetween : Bool) : Bool := flanksOnTop && !membraneBetween

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 2 = ["אמר", "אמימר"]) else
  if p = «rav-pappa» then decide ((words.drop 2).take 3 = ["משמיה", "דרב", "פפא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 6 = ["לא", "ליסחוף", "איניש", "כפלי", "עילוי", "בישרא"]) ∧
    (fatAbsorbed true m = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (f : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 24).take 3 = ["קרמא", "מפסיק", "מתתאי"]) ∧
    (fatAbsorbed f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FlanksOnTopOfMeat
