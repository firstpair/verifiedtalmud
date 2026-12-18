import VerifiedTalmud.Catalog
/-! 17a:1. Complete Rav Safra’s prayer beginning at 16b:25. The first flag indicates inclusion in the request for peace and the second a request to change motive. The additional request concerns the transition to study for its own sake. It states a hope rather than a prediction. -/
namespace Talmud.PeaceBeforeTheChangeOfMotive
open Catalog

def words : List String := ["בפמליא", "של", "מעלה", "ובפמליא", "של", "מטה", "ובין", "התלמידים", "העוסקים", "בתורתך", "בין", "עוסקין", "לשמה", "בין", "עוסקין", "שלא", "לשמה", "וכל", "העוסקין", "שלא", "לשמה", "יהי", "רצון", "שיהו", "עוסקין", "לשמה."]

abbrev prayer1622 (sincere : Bool) := (true,!sincere)
def inPassage (p : Person) : Bool := [«rav-safra»].contains p

theorem textualCase (s : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 10).take 7 = ["בין", "עוסקין", "לשמה", "בין", "עוסקין", "שלא", "לשמה"]) ∧
    ((prayer1622 s).1 = true ∧ (prayer1622 s).1 = (prayer1622 (!s)).1) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 17).take 9 = ["וכל", "העוסקין", "שלא", "לשמה", "יהי", "רצון", "שיהו", "עוסקין", "לשמה."]) ∧
    ((prayer1622 s).2 = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PeaceBeforeTheChangeOfMotive
