import VerifiedTalmud.Catalog
/-! 85b:1–2. It is a decree lest one fill the corners and mix the kinds; the flags mark a mixing of kinds and rows inclined apart. The rows are inclined one this way and one that way, so the kinds do not mix. -/
namespace Talmud.GardenBedAmongBeds
open Catalog

def paragraph1 : List String := ["גזירה", "שמא", "ימלא", "את", "הקרנות", "ולא", "יהא", "אלא", "ראש", "תור", "ירק", "מי", "לא", "תנן", "היה", "ראש", "תור", "ירק", "נכנס", "לתוך", "שדה", "אחר", "מותר", "מפני", "שנראה", "סוף", "שדה", "אין", "ראש", "תור", "בערוגה"]
def paragraph2 : List String := ["ושמואל", "אמר", "ערוגה", "בין", "הערוגות", "שנינו", "והא", "קא", "מיתערבי", "בהדדי", "בנוטה", "שורה", "לכאן", "ושורה", "לכאן"]

def words : List String := paragraph1 ++ paragraph2
abbrev mixtureForbidden (mixes inclined : Bool) : Bool := mixes && !inclined

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 31).take 2 = ["ושמואל", "אמר"]) else
  false

theorem textualCase (m i : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 5 = ["גזירה", "שמא", "ימלא", "את", "הקרנות"]) ∧
    (mixtureForbidden true false = true ∧ (mixtureForbidden m i = true ↔ m = true ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases i <;> decide

theorem consequence (m : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 41).take 5 = ["בנוטה", "שורה", "לכאן", "ושורה", "לכאן"]) ∧
    (mixtureForbidden m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.GardenBedAmongBeds
