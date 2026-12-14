import VerifiedTalmud.Catalog
/-! 48b:1–2. The flags mark that the garments touched the bier and that the bier is buried with the dead. Garments that did not touch it stay permitted. רשב״ג in a baraita is taken as Rabban Shimon ben Gamliel II. Ulla limits it to a bier buried with the dead, where the garments might be confused with shrouds; touching a bier that is not buried forbids nothing. -/
namespace Talmud.GarmentsOnTheBier
open Catalog

def paragraph1 : List String := ["התם", "משום", "מררייהו", "אי", "הכי", "היינו", "דקתני", "עלה", "אמר", "רשב\"ג", "במה", "דברים", "אמורים", "שלא", "נגעו", "במטה", "אבל", "נגעו", "במטה", "אסורין"]
def paragraph2 : List String := ["תרגמה", "עולא", "במטה", "הנקברת", "עמו", "דמחלפי", "בתכריכי", "המת"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbiddenUse (touchedBier bierBuriedWithHim : Bool) : Bool := touchedBier && bierBuriedWithHim

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 8).take 3 = ["אמר", "רשב\"ג", "במה"]) else
  if p = «ulla» then decide ((words.drop 20).take 2 = ["תרגמה", "עולא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 13).take 7 = ["שלא", "נגעו", "במטה", "אבל", "נגעו", "במטה", "אסורין"]) ∧
    (forbiddenUse true true = true ∧ forbiddenUse false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 22).take 6 = ["במטה", "הנקברת", "עמו", "דמחלפי", "בתכריכי", "המת"]) ∧
    (forbiddenUse t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.GarmentsOnTheBier
