import VerifiedTalmud.Catalog
/-! 97a:8–9. The first flag chooses Rabbi’s view, the second the scouring rather than the rinsing. For Rabbi both are in cold water. The Rabbis require scouring in hot water, as when purging vessels of gentiles; the rinsing is in cold water. -/
namespace Talmud.ScouringHotRinsingCold
open Catalog

def paragraph8 : List String := ["מריקה", "כמריקת", "הכוס", "שטיפה", "כשטיפת", "הכוס:", "ת\"ר", "מריקה", "ושטיפה", "בצונן", "דברי", "רבי", "וחכמים", "אומרים", "מריקה", "בחמין", "ושטיפה", "בצונן"]
def paragraph9 : List String := ["מ\"ט", "דרבנן", "מידי", "דהוה", "אגיעולי", "עובדי", "כוכבים", "ורבי", "אמר", "לך", "הגעלה", "לא", "קאמינא", "כי", "קאמינא", "למריקה", "ושטיפה", "דבתר", "הגעלה"]

def words : List String := paragraph8 ++ paragraph9
abbrev hotWater (rabbiView isScouring : Bool) := !rabbiView && isScouring

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 10).take 3 = ["דברי", "רבי", "וחכמים"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 7).take 5 = ["מריקה", "ושטיפה", "בצונן", "דברי", "רבי"]) ∧
    (hotWater true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 20).take 5 = ["מידי", "דהוה", "אגיעולי", "עובדי", "כוכבים"]) ∧
    (hotWater false true = true ∧ hotWater false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScouringHotRinsingCold
