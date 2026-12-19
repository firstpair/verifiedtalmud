import VerifiedTalmud.Catalog
/-! 106b:13. In the discussion of Ravina, Rav Ashi and Rava, mark whether the prohibition has an internal permission of the relevant kind. Treat teruma as unqualified in this respect. A target with that permission differs. Use the premise attributed to the whole list. Adding another case with the same absence of an exception preserves the objection, regardless of any other individual differences. -/
namespace Talmud.ACommonReplyToTheProposedSources
open Catalog

def words : List String := ["מתרומה", "שכן", "לא", "הותר", "מכללה", "מכולהו", "נמי", "שכן", "לא", "הותרו", "מכללן"]

def context106bp7 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "א\"כ", "לא", "יאמר", "לאו", "בחלב", "ותיתי", "ק\"ו", "מנבילה", "מה", "נבילה", "שלא", "ענש", "הזהיר", "חלב.", "שענש", "אינו", "דין", "שהזהיר"]
def context106bp8 : List String := ["אתא", "לקמיה", "דרבא", "א\"ל", "מנבלה", "נמי", "לא", "אתיא", "דאיכא", "למיפרך", "מה", "לנבלה", "שכן", "מטמא"]
def context106bp11 : List String := ["מערלה", "וכלאי", "הכרם", "מה", "לערלה", "וכלאי", "הכרם", "שכן", "אסורין", "בהנאה"]
def context106bp12 : List String := ["משביעית", "מה", "לשביעית", "שכן", "תופסת", "דמיה"]
def distinct (hasException : Bool) (candidates : List Bool) :=
  hasException && candidates.all (fun x => !x)
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context106bp7.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((context106bp7.drop 2).take 2 = ["לרב", "אשי"]) else
  if p = «rava» then decide ((context106bp8.drop 2).take 1 = ["דרבא"]) else
  false

theorem textualCase (target : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["מתרומה", "שכן", "לא", "הותר", "מכללה"]) ∧
    (((context106bp7.drop 5).take 4 = ["לא", "יאמר", "לאו", "בחלב"]) ∧ (distinct target [false] = target)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases target <;> decide

theorem consequence (xs : List Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["מכולהו", "נמי", "שכן", "לא", "הותרו", "מכללן"]) ∧
    (((context106bp7.drop 5).take 4 = ["לא", "יאמר", "לאו", "בחלב"] ∧ (context106bp11.drop 0).take 3 = ["מערלה", "וכלאי", "הכרם"] ∧ (context106bp12.drop 0).take 1 = ["משביעית"]) ∧ (distinct true (false :: xs) = distinct true xs ∧ distinct true [false,false,false] = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [distinct]

end Talmud.ACommonReplyToTheProposedSources
