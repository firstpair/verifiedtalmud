import VerifiedTalmud.Catalog
/-! 18a:5. Check the order of the three quoted openings before Rabbi’s comment. The count concerns three utterances, even though two come from the same verse. The first two attributions carry the same biblical coordinates, whereas the daughter’s citation names Jeremiah. -/
namespace Talmud.RabbiThreeCitations
open Catalog

def words : List String := ["בשעה", "שיצאו", "שלשתן", "צדקו", "עליהם", "את", "הדין", "הוא", "אמר", "(דברים", "לב,", "ד)", "הצור", "תמים", "פעלו", "[וגו']", "ואשתו", "אמרה", "(דברים", "לב,", "ד)", "אל", "אמונה", "ואין", "עול", "בתו", "אמרה", "(ירמיהו", "לב,", "יט)", "גדול", "העצה", "ורב", "העליליה", "אשר", "עיניך", "פקוחות", "על", "כל", "דרכי", "וגו'", "אמר", "רבי", "[כמה]", "גדולים", "צדיקים", "הללו", "שנזדמנו", "להן", "שלש", "מקראות", "של", "צדוק", "הדין", "בשעת", "צדוק", "הדין"]

def firstVerse : Nat := 12
def secondVerse : Nat := 21
def thirdVerse : Nat := 30
def commentAt : Nat := 41

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 42).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 12).take 3 = ["הצור", "תמים", "פעלו"] ∧
     (words.drop 16).take 2 = ["ואשתו", "אמרה"] ∧
     (words.drop 25).take 2 = ["בתו", "אמרה"]) ∧
    (firstVerse < secondVerse ∧ secondVerse < thirdVerse ∧ thirdVerse < commentAt) := by
  refine ⟨by decide, ?_⟩
  unfold firstVerse secondVerse thirdVerse commentAt
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 41).take 2 = ["אמר", "רבי"] ∧
     (words.drop 49).take 5 = ["שלש", "מקראות", "של", "צדוק", "הדין"]) ∧
    (((words.drop 7).take 5).drop 2 = ((words.drop 16).take 5).drop 2 ∧ ((words.drop 9).take 3) ≠ ((words.drop 27).take 3)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiThreeCitations
