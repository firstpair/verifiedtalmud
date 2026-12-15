import VerifiedTalmud.Catalog
/-! 90a:5–7. View 1 is Rabbi Yosei, who lets a man sell his peace offering; view 0 is the baraita, which voids the sale. So the baraita is not his. View 2 is Rabbi; the flag marks a Paschal lamb. Rabbi Oshaya sets the mishna by Rabbi, so a man keeps a share even in his Paschal lamb. -/
namespace Talmud.RabbiRetainsEvenInHisPaschalLamb
open Catalog

def paragraph5 : List String := ["והא", "ליכא", "לאוקמי", "כרבי", "יוסי", "דהא", "תני", "בה", "והמוכר", "עולתו", "ושלמיו", "לא", "עשה", "ולא", "כלום"]
def paragraph6 : List String := ["והשתא", "דאוקמיה", "רבי", "אושעיא", "לההיא", "בממנה", "זונה", "על", "פסחו", "ורבי", "היא", "ש\"מ", "דסבירא", "לי'", "אפילו", "בפסחו", "משייר", "איניש"]
def paragraph7 : List String := ["מאי", "היא", "דרבי", "אושעיא", "דתנן", "נתן", "לה", "מוקדשין", "באתננה", "הרי", "אלו", "מותרין"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev saleValid (view : Nat) (peaceOffering : Bool) : Bool := decide (view = 1) && peaceOffering
abbrev retains (view : Nat) (paschal : Bool) : Bool := decide (view = 2) || !paschal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 3).take 2 = ["כרבי", "יוסי"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 17).take 2 = ["רבי", "אושעיא"]) else
  if p = «rabi» then decide ((words.drop 24).take 2 = ["ורבי", "היא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 8).take 7 = ["והמוכר", "עולתו", "ושלמיו", "לא", "עשה", "ולא", "כלום"]) ∧
    (saleValid 0 p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 26).take 7 = ["ש\"מ", "דסבירא", "לי'", "אפילו", "בפסחו", "משייר", "איניש"]) ∧
    (retains 2 p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RabbiRetainsEvenInHisPaschalLamb
