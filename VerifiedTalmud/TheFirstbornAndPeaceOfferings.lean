import VerifiedTalmud.Catalog
/-! 44a:13, 44a:14. Use separate counts for days and nights. With three alternating periods in view, the stated extra day distinguishes the comparison from two nights and one day. Keep the shared time window fixed. Absence of any additional requirement defeats identity on all three. The continuation appeals to the verse and Rava’s arrangement of the two generalizations and the particular. -/
namespace Talmud.TheFirstbornAndPeaceOfferings
open Catalog

def paragraph13 : List String := ["[אמר", "מר]", "כיוצא", "בשלמים", "מאי", "ניהו", "בכור", "דנאכל", "לשני", "ימים", "ולילה", "אחד.", "במאי", "אתי", "אי", "במה", "מצינו", "איכא", "למיפרך"]
def paragraph14 : List String := ["מה", "לשלמים", "שהן", "טעונין", "סמיכה", "ונסכים", "ותנופת", "חזה", "ושוק"]
def context44ap16 : List String := ["הני", "תרי", "כללי", "דסמיכי", "אהדדי", "נינהו", "אמר", "רבא", "כדאמרי", "במערבא", "כל", "מקום", "שאתה", "מוצא", "שני", "כללות", "הסמוכים", "זה", "לזה", "-", "הטל", "פרט", "ביניהם", "ודונם", "בכלל", "ופרט."]
def context44ap15 : List String := ["אלא", "(ויקרא", "ז,", "יח)", "מאם", "האכל", "יאכל"]
def words : List String := paragraph13 ++ paragraph14

def alike (days nights : Nat) := decide (days = 2 ∧ nights = 1)
def otherRites (lean wine wave : Bool) := lean && wine && wave

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context44ap16.drop 6).take 2 = ["אמר", "רבא"]) else
  false

theorem consumptionWindow (d n : Nat) :
    ((words.drop 2).take 10 = ["כיוצא", "בשלמים", "מאי", "ניהו", "בכור", "דנאכל", "לשני", "ימים", "ולילה", "אחד."]) ∧
    (d + n = 3 → (alike d n = true ↔ d = n + 1)) := by
  refine ⟨by decide, ?_⟩
  simp [alike] <;> omega

theorem additionalRites (l w v : Bool) :
    (inPassage «rava» = true ∧
     (context44ap15.drop 4).take 3 = ["מאם", "האכל", "יאכל"] ∧
     (context44ap16.drop 20).take 3 = ["הטל", "פרט", "ביניהם"] ∧
     (words.drop 19).take 9 = ["מה", "לשלמים", "שהן", "טעונין", "סמיכה", "ונסכים", "ותנופת", "חזה", "ושוק"]) ∧
    ((alike 2 1 && otherRites l w v) ≠ alike 2 1 ↔ l = false ∨ w = false ∨ v = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases w <;> cases v <;> decide

end Talmud.TheFirstbornAndPeaceOfferings
