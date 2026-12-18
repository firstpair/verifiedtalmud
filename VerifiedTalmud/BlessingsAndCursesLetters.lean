import VerifiedTalmud.Catalog
/-! 89a:1–2. Twenty-two. Local measuring custom. -/
namespace Talmud.BlessingsAndCursesLetters
open Catalog

def paragraph1 : List String := ["(דברים", "כח,", "א)", "מוהיה", "אם", "שמוע", "תשמע", "ועד", "לעבדם", "וקללן", "בעשרים", "ושתים", "(דברים", "כח,", "טו)", "מוהיה", "אם", "לא", "תשמע", "עד", "ואין", "קונה:"]
def paragraph2 : List String := ["מקום", "שנהגו", "למוד", "בגסה", "כו':", "(סימן", "אין", "מעיינין", "ואין", "גודשין", "באגרדמין", "ובליטרא", "שלשה", "ועשר", "נפש", "משקלות", "ממחק)"]

def words : List String := paragraph1 ++ paragraph2
abbrev curseLetters3272 : Nat := 22

theorem textualCase  :
    ((words.drop 9).take 3 = ["וקללן", "בעשרים", "ושתים"]) ∧
    (curseLetters3272 = 22) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 5 = ["מקום", "שנהגו", "למוד", "בגסה", "כו':"]) ∧
    (curseLetters3272 = 22) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingsAndCursesLetters
