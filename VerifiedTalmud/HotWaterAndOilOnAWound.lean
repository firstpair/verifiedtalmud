import VerifiedTalmud.Catalog
/-! 134b:18–21. The first flag selects Rav’s view, the second says it is put directly on the wound. Rav permits it even directly; Shmuel only outside the wound so that it flows down. The first flag says the liquid is placed directly on the wound, the second that it is put on a rag, where squeezing is a concern. Only placing it outside the wound, so that it flows down, is permitted. -/
namespace Talmud.HotWaterAndOilOnAWound
open Catalog

def paragraph18 : List String := ["גופא", "אמר", "רב", "אין", "מונעין", "חמין", "ושמן", "מעל", "גבי", "מכה", "בשבת", "ושמואל", "אמר", "נותן", "חוץ", "למכה", "ושותת", "ויורד", "למכה"]
def paragraph19 : List String := ["מיתיבי", "אין", "נותנין", "שמן", "וחמין", "על", "גבי", "מוך", "ליתן", "על", "גבי", "מכה", "בשבת", "התם", "משום", "סחיטה"]
def paragraph20 : List String := ["תא", "שמע", "אין", "נותנין", "חמין", "ושמן", "על", "גבי", "מוך", "שעל", "גבי", "מכה", "בשבת", "התם", "נמי", "משום", "סחיטה"]
def paragraph21 : List String := ["תניא", "כוותיה", "דשמואל", "אין", "נותנין", "חמין", "ושמן", "על", "גבי", "מכה", "בשבת", "אבל", "נותנין", "חוץ", "למכה", "ושותת", "ויורד", "למכה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
abbrev ravPermits (ravView directOnWound : Bool) := ravView || !directOnWound
abbrev baraitaPermits (directOnWound onRag : Bool) := !directOnWound && !onRag

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 5 = ["גופא", "אמר", "רב", "אין", "מונעין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 5 = ["ושמואל", "אמר", "נותן", "חוץ", "למכה"]) else
  false

theorem textualCase (r d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 8 = ["אין", "מונעין", "חמין", "ושמן", "מעל", "גבי", "מכה", "בשבת"]) ∧
    (ravPermits r d = true ↔ r = true ∨ d = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases d <;> decide

theorem consequence (d r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 63).take 7 = ["אבל", "נותנין", "חוץ", "למכה", "ושותת", "ויורד", "למכה"]) ∧
    (baraitaPermits d r = true ↔ d = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

end Talmud.HotWaterAndOilOnAWound
