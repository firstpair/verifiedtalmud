import VerifiedTalmud.Catalog
/-! 75a:9–10. Zero marks explicit mention under the proposed interpretation. The flags indicate mother-in-law and her mother respectively. Restrict to the relatives included by the teaching. The remaining cases receive the derived classification, marked one. -/
namespace Talmud.ExplicitAndDerivedRelativesInTheDiscussion
open Catalog

def paragraph9 : List String := ["גמ׳", "הבא", "על", "אשה", "שנשא", "בתה", "לא", "קתני", "אלא", "הבא", "על", "אשה", "ובתה", "מכלל", "דתרוייהו", "לאיסורא", "ומאן", "נינהו", "חמותו", "ואם", "חמותו"]
def paragraph10 : List String := ["וקתני", "יש", "בכלל", "אשה", "ובתה", "מכלל", "דתרוייהו", "כתיבי", "בהדיא", "והנך", "מדרשא", "אתיא"]

def words : List String := paragraph9 ++ paragraph10
abbrev route119 (mother grandmother : Bool) := if mother || grandmother then 0 else 1

theorem textualCase  :
    ((words.drop 6).take 7 = ["לא", "קתני", "אלא", "הבא", "על", "אשה", "ובתה"] ∧
     (words.drop 18).take 3 = ["חמותו", "ואם", "חמותו"]) ∧
    (route119 true false = 0 ∧ route119 false true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m g : Bool) :
    ((words.drop 26).take 7 = ["מכלל", "דתרוייהו", "כתיבי", "בהדיא", "והנך", "מדרשא", "אתיא"]) ∧
    (route119 m g = 1 ↔ m = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases g <;> decide

end Talmud.ExplicitAndDerivedRelativesInTheDiscussion
