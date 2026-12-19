import VerifiedTalmud.Catalog
/-! 2b:1. Index acting with the judges, after them, and without their acting by zero through two. Stipulate that closeness to their action makes reliance more plausible. With exemption fixed, its apparent obviousness falls in this order. For a knowledgeable actor liable throughout, increasing distance makes the ruling appear easier. This is the stated order from the harder case to the one that goes without saying. -/
namespace Talmud.TwoOrdersOfObviousness
open Catalog

def words : List String := ["זו", "ואין", "צריך", "לומר", "זו", "קתני:"]

def context2ap1 : List String := ["מתני׳", "הורו", "בית", "דין", "לעבור", "על", "אחת", "מכל", "מצות", "האמורות", "בתורה", "והלך", "היחיד", "ועשה", "שוגג", "על", "פיהם", "בין", "שעשו", "ועשה", "עמהן", "בין", "שעשו", "ועשה", "אחריהן", "בין", "שלא", "עשו", "ועשה", "פטור", "מפני", "שתלה", "בב\"ד"]
def context2ap2 : List String := ["הורו", "ב\"ד", "וידע", "אחד", "מהן", "שטעו", "או", "תלמיד", "והוא", "ראוי", "להוראה", "והלך", "ועשה", "על", "פיהן", "בין", "שעשו", "ועשה", "עמהן", "בין", "שעשו", "ועשה", "אחריהן", "בין", "שלא", "עשו", "ועשה", "הרי", "זה", "חייב", "מפני", "שלא", "תלה", "בב\"ד", "זה", "הכלל", "התולה", "בעצמו", "חייב", "והתולה", "בב\"ד", "פטור:"]
def context2ap20 : List String := ["בין", "שעשו", "ועשה", "עמהן", "כו':", "למה", "ליה", "למיתנא", "כל", "הני", "בשלמא", "רישא", "לא", "זו", "אף", "זו", "קתני", "אלא", "סיפא", "דלחיובא", "איפכא", "מיבעי", "ליה"]
def proximity (position : Nat) := 2 - position
def ease (liable : Bool) (position : Nat) := if liable then position else proximity position

theorem textualCase (i j : Nat) :
    ((words.drop 0).take 6 = ["זו", "ואין", "צריך", "לומר", "זו", "קתני:"]) ∧
    (((context2ap1.drop 17).take 13 = ["בין", "שעשו", "ועשה", "עמהן", "בין", "שעשו", "ועשה", "אחריהן", "בין", "שלא", "עשו", "ועשה", "פטור"] ∧ (context2ap2.drop 15).take 15 = ["בין", "שעשו", "ועשה", "עמהן", "בין", "שעשו", "ועשה", "אחריהן", "בין", "שלא", "עשו", "ועשה", "הרי", "זה", "חייב"] ∧ (context2ap20.drop 10).take 13 = ["בשלמא", "רישא", "לא", "זו", "אף", "זו", "קתני", "אלא", "סיפא", "דלחיובא", "איפכא", "מיבעי", "ליה"]) ∧ (i < j → j ≤ 2 → ease false j < ease false i)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [ease, proximity]
  <;> omega

theorem consequence (i j : Nat) :
    ((words.drop 0).take 6 = ["זו", "ואין", "צריך", "לומר", "זו", "קתני:"]) ∧
    (((context2ap1.drop 17).take 13 = ["בין", "שעשו", "ועשה", "עמהן", "בין", "שעשו", "ועשה", "אחריהן", "בין", "שלא", "עשו", "ועשה", "פטור"] ∧ (context2ap2.drop 15).take 15 = ["בין", "שעשו", "ועשה", "עמהן", "בין", "שעשו", "ועשה", "אחריהן", "בין", "שלא", "עשו", "ועשה", "הרי", "זה", "חייב"] ∧ (context2ap20.drop 10).take 13 = ["בשלמא", "רישא", "לא", "זו", "אף", "זו", "קתני", "אלא", "סיפא", "דלחיובא", "איפכא", "מיבעי", "ליה"]) ∧ (i < j → j ≤ 2 → ease true i < ease true j ∧ ease true j + ease false j = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [ease, proximity]
  <;> omega

end Talmud.TwoOrdersOfObviousness
