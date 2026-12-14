import VerifiedTalmud.Catalog
/-! 52b:10–11. Offerings of lesser sanctity count as their owner’s property. The flags are his view and that the animal has been slaughtered. He spoke only of the living animal; after slaughter the priests receive their portions from the table of the Most High, so a priest cannot betroth with his portion. -/
namespace Talmud.LesserOfferingsAsOwnersMoney
open Catalog

def paragraph10 : List String := ["גמ׳", "נימא", "מתניתין", "דלא", "כרבי", "יוסי", "הגלילי", "דתניא", "(ויקרא", "ה,", "כא)", "ומעלה", "מעל", "בה'", "לרבות", "קדשים", "קלים", "שהן", "ממונו", "דברי", "ר'", "יוסי", "הגלילי"]
def paragraph11 : List String := ["אפי'", "תימא", "ר'", "יוסי", "הגלילי", "כי", "קאמר", "ר'", "יוסי", "הגלילי", "מחיים", "אבל", "לאחר", "שחיטה", "לא", "מאי", "טעמא", "כי", "קא", "זכו", "משלחן", "גבוה", "קא", "זכו"]

def words : List String := paragraph10 ++ paragraph11
abbrev ownersMoney (yoseiHaGelili slaughtered : Bool) : Bool := yoseiHaGelili && !slaughtered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 19).take 4 = ["דברי", "ר'", "יוסי", "הגלילי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 14).take 5 = ["לרבות", "קדשים", "קלים", "שהן", "ממונו"]) ∧
    (ownersMoney true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 33).take 5 = ["מחיים", "אבל", "לאחר", "שחיטה", "לא"]) ∧
    (ownersMoney true true = false ∧ ownersMoney false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LesserOfferingsAsOwnersMoney
