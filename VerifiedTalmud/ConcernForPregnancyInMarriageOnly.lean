import VerifiedTalmud.Catalog
/-! 69b:7–8. The first flag marks a marriage (as against licentious relations), the second concern for lineage. First answer: for lineage they were concerned, for teruma not. The flags are as before. In marriage they were concerned that she may be pregnant, in licentious relations not. -/
namespace Talmud.ConcernForPregnancyInMarriageOnly
open Catalog

def paragraph7 : List String := ["אמר", "רבה", "בר", "רב", "הונא", "ליוחסין", "חששו", "לתרומה", "לא", "חששו", "ולתרומה", "לא", "חששו", "והתניא", "הרי", "זה", "גיטיך", "שעה", "אחת", "קודם", "למיתתי", "אסורה", "לאכול", "בתרומה", "מיד"]
def paragraph8 : List String := ["אלא", "אמר", "רבה", "בר", "רב", "הונא", "בנישואין", "חששו", "בזנות", "לא", "חששו"]

def words : List String := paragraph7 ++ paragraph8
abbrev separated (marriage forLineage : Bool) : Bool := marriage || forLineage

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 0).take 5 = ["אמר", "רבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 5).take 5 = ["ליוחסין", "חששו", "לתרומה", "לא", "חששו"]) ∧
    (separated false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 31).take 5 = ["בנישואין", "חששו", "בזנות", "לא", "חששו"]) ∧
    (separated m false = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ConcernForPregnancyInMarriageOnly
