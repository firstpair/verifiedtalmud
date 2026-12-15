import VerifiedTalmud.Catalog
/-! 56b:9. Test the exact consonants after prefixing the definite article to the first proposed term. Only the cited judicial parallel is tested. The basis for relating the command to idolatry remains a question. -/
namespace Talmud.TwoWordsAndOneJudicialParallel
open Catalog

def words : List String := ["בשלמא", "אלהים", "זו", "דינין", "דכתיב", "(שמות", "כב,", "ז)", "ונקרב", "בעל", "הבית", "אל", "האלהים", "אלא", "ויצו", "זו", "ע\"ז", "מאי", "משמע"]

abbrev cited (term : String) := "ה" ++ term = "האלהים"

theorem textualCase  :
    ((words.drop 1).take 3 = ["אלהים", "זו", "דינין"] ∧
     (words.drop 8).take 5 = ["ונקרב", "בעל", "הבית", "אל", "האלהים"]) ∧
    (cited "אלהים") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["אלא", "ויצו", "זו", "ע\"ז", "מאי", "משמע"]) ∧
    (¬ cited "ויצו") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoWordsAndOneJudicialParallel
