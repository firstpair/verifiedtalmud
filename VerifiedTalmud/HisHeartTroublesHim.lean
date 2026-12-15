import VerifiedTalmud.Catalog
/-! 23b:18–20. Since he does not need it, he does not consecrate it, so it goes out to pasture. The first flag is that he needs the offering; the second that his heart troubles him. Because his heart troubles him, he consecrates it fully. The first flag is that he needs the offering; the second that his heart troubles him. -/
namespace Talmud.HisHeartTroublesHim
open Catalog

def paragraph18 : List String := ["גמ׳", "במאי", "פליגי", "ר\"מ", "סבר", "כיון", "דלא", "צריך", "ליה", "לא", "מקדיש", "ליה", "ורבנן", "סברי", "מתוך", "שלבו", "נוקפו", "גומר", "ומקדיש"]
def paragraph19 : List String := ["תנא", "בין", "שנודע", "לו", "שחטא", "ובין", "נודע", "לו", "שלא", "חטא", "פליגי", "ר\"מ", "ורבנן", "בנודע", "לו", "שחטא", "להודיעך", "כחו", "דר\"מ", "דאע\"ג", "דידע", "דחטא", "כיון", "דבעידנא", "דאפרשיה", "[לא", "ידע", "תצא", "ותרעה", "בעדר"]
def paragraph20 : List String := ["ובנודע", "לו", "שלא", "חטא", "להודיעך", "כחן", "דרבנן", "דאע\"ג", "דלא", "חטא", "כיון", "דבעידנא", "דאפרשיה", "לא", "ידע]", "לבו", "נוקפו", "הוה", "הלכך", "גמר", "ומקדיש"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev consecrates (needsIt heartTroubles : Bool) : Bool := needsIt || heartTroubles

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 7 = ["כיון", "דלא", "צריך", "ליה", "לא", "מקדיש", "ליה"]) ∧
    (consecrates false false = false ∧ consecrates true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 14).take 5 = ["מתוך", "שלבו", "נוקפו", "גומר", "ומקדיש"]) ∧
    (consecrates n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.HisHeartTroublesHim
