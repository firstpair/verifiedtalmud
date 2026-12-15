import VerifiedTalmud.Catalog
/-! 111a:11–12. The first flag marks an invalid act of intercourse, the second Rabbi Neḥemya’s view. Rabbi Neḥemya holds that invalid intercourse exempts from ḥalitza, which would make the baraita’s waiting for ḥalitza needless. The flags are as before. It is the Rabbis’, for whom invalid intercourse does not exempt from ḥalitza. -/
namespace Talmud.InvalidIntercourseAndTheRabbis
open Catalog

def paragraph11 : List String := ["אלא", "אי", "אמרת", "רבי", "נחמיה", "הא", "אמר", "ביאה", "פסולה", "פטרה"]
def paragraph12 : List String := ["אלא", "שמע", "מינה", "רבנן", "היא", "ש\"מ"]

def words : List String := paragraph11 ++ paragraph12
abbrev exemptsFromHalitza (invalidIntercourse nehemyaView : Bool) : Bool := !invalidIntercourse || nehemyaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 2).take 3 = ["אמרת", "רבי", "נחמיה"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 5).take 5 = ["הא", "אמר", "ביאה", "פסולה", "פטרה"]) ∧
    (exemptsFromHalitza true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 10).take 5 = ["אלא", "שמע", "מינה", "רבנן", "היא"]) ∧
    (exemptsFromHalitza i false = !i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.InvalidIntercourseAndTheRabbis
