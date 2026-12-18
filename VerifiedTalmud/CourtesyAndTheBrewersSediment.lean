import VerifiedTalmud.Catalog
/-! 52b:7. Rava at 52b:4 distinguishes the brewer from the teruma case. Independent consent would make the social explanation immaterial. Require authority to transfer the sediment and all remaining conditions. The offer by itself supplies no authority here. -/
namespace Talmud.CourtesyAndTheBrewersSediment
open Catalog

def words : List String := ["אבל", "הכא", "משום", "כיסופא", "הוא", "דעבד", "ואינה", "מקודשת"]

def context52bp4 : List String := ["ההוא", "סרסיא", "דקדיש", "בפרומא", "דשיכרא", "אתא", "מריה", "דשיכרא", "אשכחיה", "אמר", "ליה", "אמאי", "לא", "תיתיב", "מהאי", "חריפא", "אתא", "לקמיה", "דרבא", "אמר", "לא", "אמרו", "כלך", "אצל", "יפות", "אלא", "לענין", "תרומה", "בלבד"]
abbrev consent2005 (independent offer courtesy : Bool) := independent || (offer && !courtesy)
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context52bp4.drop 18).take 1 = ["דרבא"]) else
  false

theorem textualCase (i o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["אבל", "הכא", "משום", "כיסופא", "הוא", "דעבד"]) ∧
    (consent2005 i o false ≠ consent2005 i o true ↔ i = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem consequence (i rest : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["משום", "כיסופא", "הוא", "דעבד", "ואינה", "מקודשת"]) ∧
    ((consent2005 i true true && rest) = true ↔ i = true ∧ rest = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases rest <;> decide

end Talmud.CourtesyAndTheBrewersSediment
