import VerifiedTalmud.Catalog
/-! 41b:16. The objection to Reish Lakish continues on 42a. For the first reading of the baraita model Rabbi Meir by any of the three sets and the Sages by the entire permitting service. Track express improper intent per set, not the number of drops. Reish Lakish’s account of continuing first intention would privilege the first act. Rabbi Meir as read in the objection can reach later sets even when the first is unmarked. This precedes the proposed reinterpretations. -/
namespace Talmud.ThreeSetsOfInnerApplications
open Catalog

def words : List String := ["מיתיבי", "במה", "דברים", "אמורים", "בדמים", "הניתנין", "על", "מזבח", "החיצון"]

def context41bp7 : List String := ["א\"ר", "שמעון", "בן", "לקיש", "לא", "תימא", "טעמא", "דר'", "מאיר", "דקסבר", "מפגלין", "בחצי", "מתיר", "אלא", "הכא", "במאי", "עסקינן", "כגון", "שנתן", "את", "הקומץ", "במחשבה", "והלבונה", "בשתיקה", "קסבר", "כל", "העושה", "על", "דעת", "ראשונה", "הוא", "עושה"]
def context42ap1 : List String := ["אבל", "דמים", "הניתנין", "על", "המזבח", "הפנימי", "כגון", "ארבעים", "ושלש", "של", "יום", "הכיפורים", "ואחד", "עשר", "של", "פר", "כהן", "משיח", "ואחד", "עשר", "של", "פר", "העלם", "דבר", "של", "ציבור", "פיגל", "בין", "בראשונה", "ובין", "בשניה", "ובין", "בשלישית", "רבי", "מאיר", "אומר", "פיגול", "וחייבין", "עליו", "כרת", "וחכמים", "אומרים", "אין", "בו", "כרת", "עד", "שיפגל", "בכל", "המתיר"]
def anySet (a b c : Bool) := a || b || c
def everySet (a b c : Bool) := a && b && c
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context41bp7.drop 0).take 4 = ["א\"ר", "שמעון", "בן", "לקיש"]) else
  if p = «rabbi-meir» then decide ((context42ap1.drop 33).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 9 = ["מיתיבי", "במה", "דברים", "אמורים", "בדמים", "הניתנין", "על", "מזבח", "החיצון"]) ∧
    (((context42ap1.drop 7).take 19 = ["ארבעים", "ושלש", "של", "יום", "הכיפורים", "ואחד", "עשר", "של", "פר", "כהן", "משיח", "ואחד", "עשר", "של", "פר", "העלם", "דבר", "של", "ציבור"] ∧ (context42ap1.drop 26).take 7 = ["פיגל", "בין", "בראשונה", "ובין", "בשניה", "ובין", "בשלישית"] ∧ (context42ap1.drop 40).take 9 = ["וחכמים", "אומרים", "אין", "בו", "כרת", "עד", "שיפגל", "בכל", "המתיר"]) ∧ (anySet a b c ≠ everySet a b c ↔ a ≠ b ∨ b ≠ c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 4 = ["מיתיבי", "במה", "דברים", "אמורים"]) ∧
    (((context42ap1.drop 7).take 19 = ["ארבעים", "ושלש", "של", "יום", "הכיפורים", "ואחד", "עשר", "של", "פר", "כהן", "משיח", "ואחד", "עשר", "של", "פר", "העלם", "דבר", "של", "ציבור"] ∧ (context42ap1.drop 26).take 7 = ["פיגל", "בין", "בראשונה", "ובין", "בשניה", "ובין", "בשלישית"] ∧ (context42ap1.drop 40).take 9 = ["וחכמים", "אומרים", "אין", "בו", "כרת", "עד", "שיפגל", "בכל", "המתיר"]) ∧ (anySet a b c ≠ a ↔ a = false ∧ (b = true ∨ c = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.ThreeSetsOfInnerApplications
