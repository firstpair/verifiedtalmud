import VerifiedTalmud.Catalog
/-! 22b:11–12. Use the passage’s proposed selection criteria. Pulling applies to movable objects alone, placing it outside both lists despite Shmuel’s separate teaching. In the historical acquisition comparison the adult acts on his own initiative. The later answer distinguishes an animal responding to its owner. Model the stated contrast with direct pulling. -/
namespace Talmud.PullingAndRespondingToACall
open Catalog

def paragraph11 : List String := ["בשלמא", "לתנא", "דידן", "מילתא", "דאיתא", "במטלטלי", "לא", "קתני", "דליתא", "במטלטלי", "קתני", "אלא", "לתנא", "ברא", "ניתני", "משיכה", "כי", "קתני", "מילתא", "דאיתא", "בין", "במקרקעי", "בין", "במטלטלי", "משיכה", "דבמטלטלי", "איתא", "במקרקעי", "ליתא", "לא", "קתני"]
def paragraph12 : List String := ["כיצד", "תקפו", "ובא", "אצלו", "קנאו", "קראו", "ובא", "אצלו", "לא", "קנאו", "וקראו", "לא", "והתניא", "כיצד", "במסירה", "אחזה", "בטלפה", "בשערה", "באוכף", "שעליה", "בשליף", "שעליה", "בפרומביא", "שבפיה", "ובזוג", "שבצוארה", "קנאה"]

def words : List String := paragraph11 ++ paragraph12
def context22bp10 : List String := ["אמר", "שמואל", "עבד", "כנעני", "נקנה", "במשיכה", "כיצד", "תקפו", "ובא", "אצלו", "קנאו", "קראו", "ובא", "אצלו", "לא", "קנאו"]
def context22bp14 : List String := ["אמרי", "בהמה", "אדעתא", "דמרה", "אזלה", "עבד", "אדעתיה", "דנפשיה", "קאזיל", "אמר", "רב", "אשי", "עבד", "קטן", "כבהמה", "דמי"]
def listed (outer land movables : Bool) := if outer then land && movables else !movables
def effectivePull (direct followsOwner : Bool) := direct || followsOwner
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context22bp10.drop 0).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 5 = ["מילתא", "דאיתא", "במטלטלי", "לא", "קתני"] ∧
     (words.drop 24).take 7 = ["משיכה", "דבמטלטלי", "איתא", "במקרקעי", "ליתא", "לא", "קתני"]) ∧
    (((context22bp14.drop 1).take 8 = ["בהמה", "אדעתא", "דמרה", "אזלה", "עבד", "אדעתיה", "דנפשיה", "קאזיל"]) ∧ (listed false false true = false ∧ listed true false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (direct : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 32).take 9 = ["תקפו", "ובא", "אצלו", "קנאו", "קראו", "ובא", "אצלו", "לא", "קנאו"] ∧
     (words.drop 44).take 2 = ["כיצד", "במסירה"]) ∧
    (((context22bp14.drop 1).take 8 = ["בהמה", "אדעתא", "דמרה", "אזלה", "עבד", "אדעתיה", "דנפשיה", "קאזיל"]) ∧ (effectivePull direct false = true ↔ direct = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases direct <;> decide

end Talmud.PullingAndRespondingToACall
