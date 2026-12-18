import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 4a:4-7. Rabbi Yonatan reports two favorable answers among three problematic requests. Saul’s was favorable and Jephthah’s was not.
MODEL: Use binary favorable-answer counts and test the aggregate against each identified answer.
-/
namespace Talmud.ThreePetitions
open Catalog

def test (v : Person) (servant saul jephthah : Person) (first second third : Nat) := v=«rabbi-yonatan-reported-by-shmuel-bar-nahmani» ∧ servant=«eliezer» ∧ saul=«king-saul» ∧ jephthah=«yiftach» ∧ first≤1 ∧ second≤1 ∧ third≤1 ∧ first+second+third=2

def attribution4 : List String := ["א\"ר", "שמואל", "בר", "נחמני", "אמר", "רבי", "יונתן", "שלשה", "שאלו", "שלא", "כהוגן", "לשנים", "השיבוהו", "כהוגן", "לאחד", "השיבוהו", "שלא", "כהוגן", "ואלו", "הן", "אליעזר", "עבד", "אברהם", "ושאול", "בן", "קיש", "ויפתח", "הגלעדי"]
def attribution5 : List String := ["אליעזר", "עבד", "אברהם", "דכתיב", "(בראשית", "כד,", "יד)", "והיה", "הנערה", "אשר", "אומר", "אליה", "הטי", "נא", "כדך", "וגו'", "יכול", "אפי'", "חיגרת", "אפי'", "סומא", "השיבו", "כהוגן", "ונזדמנה", "לו", "רבקה"]
def attribution6 : List String := ["שאול", "בן", "קיש", "דכתיב", "(שמואל", "א", "יז,", "כה)", "והיה", "האיש", "אשר", "יכנו", "יעשרנו", "המלך", "עושר", "גדול", "ואת", "בתו", "יתן", "לו", "יכול", "אפי'", "עבד", "אפילו", "ממזר", "השיבו", "כהוגן", "ונזדמן", "לו", "דוד"]

def participant (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((attribution4.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «eliezer» then decide ((attribution4.drop 20).take 1 = ["אליעזר"]) else
  if p = «abraham» then decide ((attribution4.drop 22).take 1 = ["אברהם"]) else
  if p = «kish-father-of-saul» then decide ((attribution4.drop 25).take 1 = ["קיש"]) else
  if p = «rebecca» then decide ((attribution5.drop 25).take 1 = ["רבקה"]) else
  if p = «king-david» then decide ((attribution6.drop 29).take 1 = ["דוד"]) else
  false

theorem criterion (a b : Nat) :
    (participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «eliezer» = true ∧
     participant «abraham» = true ∧
     participant «kish-father-of-saul» = true ∧
     participant «rebecca» = true ∧
     participant «king-david» = true) ∧
    (test «rabbi-yonatan-reported-by-shmuel-bar-nahmani» «eliezer» «king-saul» «yiftach» a b 0 ↔ a=1 ∧ b=1) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yonatan-reported-by-shmuel-bar-nahmani»,«king-saul»,«yiftach»] at * <;> grind

theorem boundary (a c : Nat) :
    (participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «eliezer» = true ∧
     participant «abraham» = true ∧
     participant «kish-father-of-saul» = true ∧
     participant «rebecca» = true ∧
     participant «king-david» = true) ∧
    (test «rabbi-yonatan-reported-by-shmuel-bar-nahmani» «eliezer» «king-saul» «yiftach» a 1 c ↔ a+c=1) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yonatan-reported-by-shmuel-bar-nahmani»,«king-saul»,«yiftach»] at * <;> grind

end Talmud.ThreePetitions
