import VerifiedTalmud.Catalog
/-! 99b:12. Compare the starting word positions of the three similes. The first and last use the same singular verb around the intervening plural form. Subtract their starting positions from the three similes. Only the comparison referring explicitly to the words of Torah remains. -/
namespace Talmud.LakishAndRavaOnTeachingAnotherChild
open Catalog

def words : List String := ["אמר", "ריש", "לקיש", "כל", "המלמד", "את", "בן", "חבירו", "תורה", "מעלה", "עליו", "הכתוב", "כאילו", "עשאו", "שנאמר", "(בראשית", "יב,", "ה)", "ואת", "הנפש", "אשר", "עשו", "בחרן", "ר'", "(אליעזר)", "אומר", "כאילו", "עשאן", "לדברי", "תורה", "שנאמר", "(דברים", "כט,", "ח)", "ושמרתם", "את", "דברי", "הברית", "הזאת", "ועשיתם", "אותם", "רבא", "אמר", "כאילו", "עשאו", "לעצמו", "שנאמר", "ועשיתם", "אותם", "אל", "תקרי", "אותם", "אלא", "אתם"]

def readings : List Nat := [12, 26, 43]
def sameVerb : List Nat := [12, 43]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «rava» then decide ((words.drop 41).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 3 = ["כאילו", "עשאו", "שנאמר"] ∧
     (words.drop 26).take 4 = ["כאילו", "עשאן", "לדברי", "תורה"] ∧
     (words.drop 43).take 3 = ["כאילו", "עשאו", "לעצמו"]) ∧
    (readings.Pairwise (· < ·) ∧ readings.head? = sameVerb.head? ∧ readings.getLast? = sameVerb.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 4).take 5 = ["המלמד", "את", "בן", "חבירו", "תורה"] ∧
     (words.drop 26).take 4 = ["כאילו", "עשאן", "לדברי", "תורה"] ∧
     (words.drop 41).take 5 = ["רבא", "אמר", "כאילו", "עשאו", "לעצמו"]) ∧
    (readings.filter (fun i => !sameVerb.contains i) = [26]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LakishAndRavaOnTeachingAnotherChild
