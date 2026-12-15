import VerifiedTalmud.Catalog
/-! 115b:2–5. The first analogy is to an eligible offering. Edible remnants in the list lack that property. The second analogy requires a concluding rite. Compare the two conditions for otherwise eligible material. -/
namespace Talmud.FitnessAndFinalityInOutsideService
open Catalog

def paragraph2 : List String := ["המעלה", "מבשר", "חטאת", "[וכו']:", "ת\"ר", "מנין", "למעלה", "מבשר", "חטאת", "ומבשר", "אשם", "ומבשר", "קדשי", "קדשים", "ומבשר", "קדשים", "קלים", "וממותר", "העומר", "ושתי", "הלחם", "ולחם", "הפנים", "ושירי", "מנחות", "שפטור"]
def paragraph3 : List String := ["ת\"ל", "עולה", "מה", "עולה", "שהיא", "ראויה", "להעלאה", "אף", "כל", "שראויה", "להעלאה"]
def paragraph4 : List String := ["מנין", "שאף", "היוצק", "והבולל", "והפותת", "והמולח", "והמניף", "והמגיש", "והמסדר", "השלחן", "והמטיב", "את", "הנרות", "והקומץ", "והמקבל", "בחוץ", "שפטור"]
def paragraph5 : List String := ["ת\"ל", "(ויקרא", "יז,", "ח)", "אשר", "יעלה", "עולה", "או", "זבח", "מה", "העלאה", "שהיא", "גמר", "עבודה", "אף", "כל", "שהוא", "גמר", "עבודה:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev inScope (fit finalAct : Bool) := fit && finalAct

theorem textualCase (f : Bool) :
    ((words.drop 23).take 3 = ["ושירי", "מנחות", "שפטור"] ∧
     (words.drop 28).take 9 = ["מה", "עולה", "שהיא", "ראויה", "להעלאה", "אף", "כל", "שראויה", "להעלאה"]) ∧
    (inScope false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 50).take 4 = ["והקומץ", "והמקבל", "בחוץ", "שפטור"] ∧
     (words.drop 63).take 10 = ["מה", "העלאה", "שהיא", "גמר", "עבודה", "אף", "כל", "שהוא", "גמר", "עבודה:"]) ∧
    (inScope f false ≠ inScope f true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FitnessAndFinalityInOutsideService
