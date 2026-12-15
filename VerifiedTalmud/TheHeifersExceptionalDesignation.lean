import VerifiedTalmud.Catalog
/-! 23b:4–5. Fix certainty of the disqualifying event. The proposed inference initially assumes no separate basis for applying the rule. The special sin offering designation can apply the rule even under the maintenance classification. The case of mere suspicion is outside this model. -/
namespace Talmud.TheHeifersExceptionalDesignation
open Catalog

def paragraph4 : List String := ["ע\"כ", "לא", "פליגי", "אלא", "בחששא", "אבל", "היכא", "דודאי", "רבעה", "פסלה", "ש\"מ", "דפרה", "קדשי", "מזבח", "היא", "דאי", "קדשי", "בדק", "הבית", "מי", "מיפסלא", "בה", "רביעה"]
def paragraph5 : List String := ["שאני", "פרה", "דחטאת", "קרייה", "רחמנא"]

def words : List String := paragraph4 ++ paragraph5
abbrev disqualified (certain altar sinDesignation : Bool) := certain && (altar || sinDesignation)

theorem textualCase (a : Bool) :
    ((words.drop 5).take 5 = ["אבל", "היכא", "דודאי", "רבעה", "פסלה"] ∧
     (words.drop 10).take 5 = ["ש\"מ", "דפרה", "קדשי", "מזבח", "היא"]) ∧
    (disqualified true a false = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 23).take 5 = ["שאני", "פרה", "דחטאת", "קרייה", "רחמנא"]) ∧
    (disqualified true false true = true ∧ disqualified true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheHeifersExceptionalDesignation
