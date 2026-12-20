import VerifiedTalmud.Catalog
/-! 75a:9, 75a:10–11, 75a:12, 75a:19. Use ordered stages of purification, later eligibility meaning a stricter requirement. If the two touching thresholds differ, forbidding the reversed order forces the tithe threshold first. Model the required consequence as present for eating and absent for mere contact. A reference to contact alone fails the proposed analogy. Compare permission and consequence as separate coordinates. Matching the status of contact to eating for restriction alone still permits a difference over the stated consequence. Inside the narrative a counterexample requires both the reported injury and the paternity inference. The reply challenges the latter. The model draws no clinical conclusion. -/
namespace Talmud.ContactEatingAndACounterexample
open Catalog

def paragraph9 : List String := ["ואיפוך", "אנא", "מסתברא", "כי", "היכי", "דחמירא", "אכילה", "דתרומה", "מאכילה", "דמעשר", "ה\"נ", "חמירא", "נגיעה", "דתרומה", "מנגיעה", "דמעשר"]
def paragraph10 : List String := ["ואיבעית", "אימא", "נגיעה", "דתרומה", "מהכא", "נפקא", "(ויקרא", "יב,", "ד)", "בכל", "קדש", "לא", "תגע", "אזהרה", "לאוכל", "או", "אינו", "אלא", "לנוגע"]
def paragraph11 : List String := ["ת\"ל", "בכל", "קדש", "לא", "תגע", "ואל", "המקדש", "לא", "תבא", "מקיש", "קדש", "למקדש", "מה", "מקדש", "דבר", "שיש", "בו", "נטילת", "נשמה", "אף", "קדש", "דבר", "שיש", "בו", "נטילת", "נשמה", "ובנגיעה", "נטילת", "נשמה", "ליכא"]
def paragraph12 : List String := ["והאי", "דאפקיה", "בלשון", "נגיעה", "הכי", "קאמר", "נגיעה", "כאכילה:"]
def paragraph19 : List String := ["וניקב", "לא", "מוליד", "והא", "ההוא", "גברא", "דסליק", "לדיקלא"]
def context75ap8 : List String := ["דתניא", "וטמא", "יכול", "לכל", "ת\"ל", "וטהר", "אי", "וטהר", "יכול", "לכל", "ת\"ל", "וטמא", "הא", "כיצד", "כאן", "למעשר", "כאן", "לתרומה"]
def context75bp1 : List String := ["וחרזיה", "סילוא", "בביצים", "ונפק", "מיניה", "כחוט", "דמוגלא", "ואוליד", "הא", "שלח", "שמואל", "לקמיה", "דרב", "ואמר", "ליה", "צא", "וחזר", "על", "בניו", "מאין", "הם"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph19

def earlier (tithe teruma : Nat) := decide (tithe < teruma)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context75bp1.drop 9).take 2 = ["שלח", "שמואל"]) else
  if p = «rav» then decide ((context75bp1.drop 11).take 2 = ["לקמיה", "דרב"]) else
  false

theorem directionOfComparison (m t : Nat) :
    ((context75ap8.drop 14).take 4 = ["כאן", "למעשר", "כאן", "לתרומה"] ∧
     (words.drop 3).take 7 = ["כי", "היכי", "דחמירא", "אכילה", "דתרומה", "מאכילה", "דמעשר"]) ∧
    (m ≠ t → earlier t m = false → earlier m t = true) := by
  refine ⟨by decide, ?_⟩
  simp [earlier] <;> omega

theorem theSanctuaryAnalogy (eat touch : Bool) :
    ((words.drop 29).take 6 = ["אזהרה", "לאוכל", "או", "אינו", "אלא", "לנוגע"] ∧
     (words.drop 61).take 4 = ["ובנגיעה", "נטילת", "נשמה", "ליכא"]) ∧
    ((eat || (touch && false)) = false ↔ eat = false) := by
  refine ⟨by decide, ?_⟩
  cases eat <;> cases touch <;> decide

theorem whichEquality (restricted penalty : Bool) :
    ((words.drop 71).take 2 = ["נגיעה", "כאכילה:"]) ∧
    ((restricted, false) ≠ (restricted, penalty) ↔ penalty = true) := by
  refine ⟨by decide, ?_⟩
  cases restricted <;> cases penalty <;> decide

theorem challengedExample (injury father : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (context75bp1.drop 15).take 6 = ["צא", "וחזר", "על", "בניו", "מאין", "הם"] ∧
     (words.drop 76).take 5 = ["והא", "ההוא", "גברא", "דסליק", "לדיקלא"]) ∧
    ((injury && father) ≠ injury ↔ injury = true ∧ father = false) := by
  refine ⟨by decide, ?_⟩
  cases injury <;> cases father <;> decide

end Talmud.ContactEatingAndACounterexample
