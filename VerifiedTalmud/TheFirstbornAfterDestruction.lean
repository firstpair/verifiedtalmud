import VerifiedTalmud.Catalog
/-! 21a:21–22. The rite took place while the Temple stood. After destruction the hypothetical current fitness condition fails. Holding other requirements fixed, permission for the meat entails present eligibility of the blood were it still available. -/
namespace Talmud.TheFirstbornAfterDestruction
open Catalog

def paragraph21 : List String := ["לעולם", "קסבר", "קדושה", "ראשונה", "קידשה", "לשעתה", "ולא", "קידשה", "לעתיד", "לבא", "והכא", "במאי", "עסקינן", "כגון", "שנזרק", "דמו", "של", "בכור", "בפני", "הבית", "וחרב", "הבית", "ועדיין", "בשרו", "קיים"]
def paragraph22 : List String := ["כיון", "דאי", "איתיה", "לדם", "לא", "בר", "זריקה", "הוא", "אתי", "בשר", "יליף", "מדם"]

def words : List String := paragraph21 ++ paragraph22
abbrev edible (earlierRite currentlyFit : Bool) := earlierRite && currentlyFit

theorem textualCase  :
    ((words.drop 14).take 11 = ["שנזרק", "דמו", "של", "בכור", "בפני", "הבית", "וחרב", "הבית", "ועדיין", "בשרו", "קיים"]) ∧
    (edible true false = false ∧ edible true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e f : Bool) :
    ((words.drop 25).take 12 = ["כיון", "דאי", "איתיה", "לדם", "לא", "בר", "זריקה", "הוא", "אתי", "בשר", "יליף", "מדם"]) ∧
    (edible e f = true → f = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases f <;> decide

end Talmud.TheFirstbornAfterDestruction
