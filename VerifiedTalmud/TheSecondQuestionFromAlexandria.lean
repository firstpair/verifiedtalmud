import VerifiedTalmud.Catalog
/-! 69b:19, 69b:20, 69b:21. The case concerns a daughter born after remarriage to a former spouse following an intervening marriage. Assume a restriction on the parents’ union. The question asks whether it also affects the daughter’s eligibility. Require both the proposed comparison of scope and a comparable change in the mother’s status. The second consideration challenges the analogy with the high priest and a widow. The reply on the next page limits the textual predicate to the woman. Under that reading no child restriction follows from this particular union alone. Other grounds of ineligibility are outside the question. -/
namespace Talmud.TheSecondQuestionFromAlexandria
open Catalog

def paragraph19 : List String := ["בת", "משולחת", "מה", "היא", "לכהן"]
def paragraph20 : List String := ["מי", "אמרינן", "קל", "וחומר", "ומה", "אלמנה", "לכ\"ג", "שאין", "איסורה", "שוה", "בכל", "בנה", "פגום", "זו", "שאיסורה", "שוה", "בכל", "אינו", "דין", "שבנה", "פגום", "או", "דילמא", "מה", "לאלמנה", "לכהן", "גדול", "שהיא", "עצמה", "מתחללת"]
def paragraph21 : List String := ["אמר", "להן"]
def context69bp17 : List String := ["ת\"ר", "שנים", "עשר", "דברים", "שאלו", "אנשי", "אלכסנדריא", "את", "רבי", "יהושע", "בן", "חיננא", "ג'", "דברי", "חכמה", "ג'", "דברי", "הגדה", "ג'", "דברי", "בורות", "ג'", "דברי", "דרך", "ארץ"]
def context70ap1 : List String := ["היא", "תועבה", "ואין", "בניה", "תועבין"]
def words : List String := paragraph19 ++ paragraph20 ++ paragraph21

def inheritedBar (parentalBar extendsToChild : Bool) := parentalBar && extendsToChild
def comparison (wide sameGround : Bool) := wide && sameGround

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context69bp17.drop 8).take 4 = ["רבי", "יהושע", "בן", "חיננא"]) else
  false

theorem question (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 5 = ["בת", "משולחת", "מה", "היא", "לכהן"]) ∧
    (inheritedBar p true ≠ inheritedBar p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem widow (w s : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 6 = ["אלמנה", "לכ\"ג", "שאין", "איסורה", "שוה", "בכל"] ∧
     (words.drop 28).take 7 = ["מה", "לאלמנה", "לכהן", "גדול", "שהיא", "עצמה", "מתחללת"]) ∧
    (comparison w s ≠ w ↔ w = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem reply (p : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context70ap1.drop 0).take 5 = ["היא", "תועבה", "ואין", "בניה", "תועבין"] ∧
     (words.drop 35).take 2 = ["אמר", "להן"]) ∧
    (inheritedBar p false = false ∧ (inheritedBar p true = true ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheSecondQuestionFromAlexandria
