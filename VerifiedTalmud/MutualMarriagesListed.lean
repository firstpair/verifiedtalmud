import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 85a:6. The flags record that each group may marry into the other. The mishna lists only marriages permitted both ways. A priest may not marry a ḥalala, so the marriage is not permitted both ways. -/
namespace Talmud.MutualMarriagesListed
open Catalog

def words : List String := ["א\"ל", "רב", "הונא", "בריה", "דרב", "יהושע", "כל", "היכא", "דהני", "נסבי", "מהני", "והני", "נסבי", "מהני", "קתני", "כהן", "כיון", "דאילו", "בעי", "למינסב", "חללה", "אסירא", "ליה", "לא", "קתני", "אתו", "לקמיה", "דרב", "אידי", "בר", "אבין", "אמר", "להו", "דרדקי", "הכי", "אמר", "רב", "יהודה", "אמר", "רב", "לא", "הוזהרו", "כשרות", "לינשא", "לפסולים:"]

abbrev taught (theyMayMarryUs weMayMarryThem : Bool) : Bool := theyMayMarryUs && weMayMarryThem

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 1).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rav» then decide ((words.drop 34).take 3 = ["הכי", "אמר", "רב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-yehoshua-father-of-rav-huna» then decide ((words.drop 3).take 3 = ["בריה", "דרב", "יהושע"]) else
  if p = «rav-idi-bar-avin-unspecified» then decide ((words.drop 27).take 4 = ["דרב", "אידי", "בר", "אבין"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 36).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «rav-yehoshua-father-of-rav-huna» = true ∧
     participant «rav-idi-bar-avin-unspecified» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    ((inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 9 = ["כל", "היכא", "דהני", "נסבי", "מהני", "והני", "נסבי", "מהני", "קתני"]) ∧
    (taught a b = true ↔ a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (participant «rav-yehoshua-father-of-rav-huna» = true ∧
     participant «rav-idi-bar-avin-unspecified» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    ((inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 9 = ["כיון", "דאילו", "בעי", "למינסב", "חללה", "אסירא", "ליה", "לא", "קתני"]) ∧
    (taught true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MutualMarriagesListed
