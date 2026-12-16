import VerifiedTalmud.Catalog
/-! 54a:3–4. The second paragraph locates the commandment in another clause and repeats the eight words listing the four circumstances. This checks the textual enumeration only. Every pair in the final eight words starts with the same marker. The four terms following it differ. -/
namespace Talmud.TheRepeatedFourAlternativesInYevamot
open Catalog

def paragraph3 : List String := ["מנא", "הני", "מילי", "דתנו", "רבנן", "(דברים", "כה,", "ה)", "יבמה", "יבא", "עליה", "מצוה", "דבר", "אחר", "יבמה", "יבא", "עליה", "בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון"]
def paragraph4 : List String := ["והא", "אפיקתיה", "למצוה", "למצוה", "(דברים", "כה,", "ז)", "מואם", "לא", "יחפוץ", "האיש", "נפקא", "הא", "חפץ", "יבם", "וכי", "אתא", "קרא", "בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון"]

def words : List String := paragraph3 ++ paragraph4
abbrev lastEight110 (p : List String) := (p.reverse.take 8).reverse

theorem textualCase  :
    ((words.drop 8).take 6 = ["יבמה", "יבא", "עליה", "מצוה", "דבר", "אחר"] ∧
     (words.drop 17).take 8 = ["בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון"] ∧
     (words.drop 32).take 4 = ["מואם", "לא", "יחפוץ", "האיש"] ∧
     (words.drop 43).take 8 = ["בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון"]) ∧
    (lastEight110 paragraph3 = lastEight110 paragraph4 ∧ (lastEight110 paragraph4).length = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["דבר", "אחר", "יבמה", "יבא", "עליה"] ∧
     (words.drop 17).take 8 = ["בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון"]) ∧
    (let xs := lastEight110 paragraph3; xs[0]? = xs[2]? ∧ xs[2]? = xs[4]? ∧ xs[4]? = xs[6]? ∧ [xs[1]?,xs[3]?,xs[5]?,xs[7]?].Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRepeatedFourAlternativesInYevamot
