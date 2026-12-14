import VerifiedTalmud.Catalog
/-! 24a:19–20. The first flag marks a time before the giving of the Torah, the second Rabbi Eliezer’s rule forbidding animals bought from gentiles. The answer holds only for the view that Yitro came before the giving of the Torah; for the other view the objection stands. -/
namespace Talmud.OfferingsBeforeSinaiFromGentiles
open Catalog

def paragraph19 : List String := ["מיתיבי", "(שמות", "י,", "כה)", "ויאמר", "משה", "גם", "אתה", "תתן", "בידנו", "זבחים", "ועולות", "קודם", "מתן", "תורה", "שאני"]
def paragraph20 : List String := ["ת\"ש", "(שמות", "יח,", "יב)", "ויקח", "יתרו", "חתן", "משה", "עולה", "וזבחים", "לאלהים", "יתרו", "נמי", "קודם", "מתן", "תורה", "הוה", "הניחא", "למ\"ד", "יתרו", "קודם", "מתן", "תורה", "הוה", "אלא", "למ\"ד"]

def words : List String := paragraph19 ++ paragraph20
abbrev accepted (beforeSinai forbidsGentile : Bool) : Bool := beforeSinai || !forbidsGentile

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 4).take 2 = ["ויאמר", "משה"]) else
  if p = «yitro» then decide ((words.drop 21).take 3 = ["יתרו", "חתן", "משה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «moses» = true ∧
     inPassage «yitro» = true ∧
     (words.drop 12).take 4 = ["קודם", "מתן", "תורה", "שאני"]) ∧
    (accepted b true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «moses» = true ∧
     inPassage «yitro» = true ∧
     (words.drop 27).take 6 = ["יתרו", "נמי", "קודם", "מתן", "תורה", "הוה"]) ∧
    (accepted true true = true ∧ accepted false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OfferingsBeforeSinaiFromGentiles
