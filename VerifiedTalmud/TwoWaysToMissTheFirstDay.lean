import VerifiedTalmud.Catalog
/-! 80a:11–12, 80a:18. The proposed comparison pairs a later Passover with the final festival day, day eight from the impurity. For Ulla, subsequent Festival offerings depend on eligibility on the first day. Compare with an independent later opportunity. For those originally excluded compare Rav Huna’s denial and Rav Adda bar Ahava’s allowance. Require later fitness and hold other second-Passover conditions fixed. -/
namespace Talmud.TwoWaysToMissTheFirstDay
open Catalog

def paragraph11 : List String := ["השתא", "נמי", "מדחהו", "אתה", "מפסחו", "אפשר", "דעביד", "בשני"]
def paragraph12 : List String := ["במת", "נמי", "אפשר", "דעביד", "בשביעי", "דהוה", "ליה", "שמיני", "שלו"]
def paragraph18 : List String := ["איתמר", "היו", "רובן", "טמאי", "מתים", "ומיעוטן", "זבין"]
def context80ap8 : List String := ["ועולא", "אמר", "משלחין", "אחד", "מהן", "לדרך", "רחוקה", "ויטמאנו", "בשרץ"]
def context80ap10 : List String := ["ויטמאנו", "במת", "מדחהו", "אתה", "מחגיגתו"]
def context80ap13 : List String := ["קסבר", "עולא", "כולהו", "תשלומין", "דראשון", "נינהו", "דחזי", "בראשון", "חזי", "בכולהו", "וכל", "היכא", "דלא", "חזי", "בראשון", "לא", "חזי", "בכולהו"]
def context80ap19 : List String := ["רב", "הונא", "אמר", "אין", "תשלומין", "לפסח", "הבא", "בטומאה", "ורב", "אדא", "בר", "אהבה", "אמר", "יש", "תשלומין", "לפסח", "הבא", "בטומאה"]
def words : List String := paragraph11 ++ paragraph12 ++ paragraph18

def later (firstEligible nowEligible : Bool) := firstEligible && nowEligible
def canComplete (communityImpure qualified allow : Bool) := qualified && (!communityImpure || allow)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((context80ap8.drop 0).take 2 = ["ועולא", "אמר"]) else
  if p = «rav-huna» then decide ((context80ap19.drop 0).take 2 = ["רב", "הונא"]) else
  if p = «rav-adda-b-ahavah-(i)» then decide ((context80ap19.drop 8).take 4 = ["ורב", "אדא", "בר", "אהבה"]) else
  false

theorem seventhDay (f n : Bool) :
    (inPassage «ulla» = true ∧
     (context80ap10.drop 2).take 3 = ["מדחהו", "אתה", "מחגיגתו"] ∧
     (context80ap13.drop 6).take 4 = ["דחזי", "בראשון", "חזי", "בכולהו"] ∧
     (words.drop 5).take 3 = ["אפשר", "דעביד", "בשני"] ∧
     (words.drop 12).take 5 = ["בשביעי", "דהוה", "ליה", "שמיני", "שלו"]) ∧
    (later f n ≠ n ↔ f = false ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases n <;> decide

theorem majorityImpure (c q : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 18).take 6 = ["היו", "רובן", "טמאי", "מתים", "ומיעוטן", "זבין"]) ∧
    (canComplete c q true ≠ canComplete c q false ↔ c = true ∧ q = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases q <;> decide

end Talmud.TwoWaysToMissTheFirstDay
