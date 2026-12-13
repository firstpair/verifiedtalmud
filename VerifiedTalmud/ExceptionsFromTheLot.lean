import VerifiedTalmud.Catalog
/-! 122a:12. Joshua and Caleb are excluded from the lottery. The discussion rejects the idea that they received nothing. The recipient of the requested town is Joshua. Once he is set aside, Caleb is the only other exception in the pair. -/
namespace Talmud.ExceptionsFromTheLot
open Catalog

def words : List String := ["ולא", "נתחלקה", "אלא", "בגורל", "שנאמר", "אך", "בגורל", "תנא", "אך", "בגורל", "יצאו", "יהושע", "וכלב", "למאי", "אילימא", "דלא", "שקול", "כלל", "השתא", "דלאו", "דידהו", "שקול", "דידהו", "מיבעיא", "אלא", "שלא", "נטלו", "בגורל", "אלא", "ע\"פ", "ה'", "יהושע", "דכתיב", "(יהושע", "יט,", "נ)", "על", "פי", "ה'", "נתנו", "לו", "את", "העיר", "אשר", "שאל", "את", "תמנת", "סרח", "בהר", "אפרים"]

def exempt (p : Person) := p = «joshua» ∨ p = «caleb»

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 11).take 1 = ["יהושע"]) else
  if p = «caleb» then decide ((words.drop 12).take 1 = ["וכלב"]) else
  false

theorem textualCase  :
    (inPassage «joshua» = true ∧
     inPassage «caleb» = true ∧
     (words.drop 10).take 3 = ["יצאו", "יהושע", "וכלב"] ∧
     (words.drop 24).take 4 = ["אלא", "שלא", "נטלו", "בגורל"]) ∧
    (exempt «joshua» ∧ exempt «caleb» ∧ «joshua» ≠ «caleb») := by
  refine ⟨by decide, ?_⟩
  unfold exempt
  decide

theorem consequence (p : Person) :
    (inPassage «joshua» = true ∧
     inPassage «caleb» = true ∧
     (words.drop 39).take 9 = ["נתנו", "לו", "את", "העיר", "אשר", "שאל", "את", "תמנת", "סרח"]) ∧
    (exempt p → p ≠ «joshua» → p = «caleb») := by
  refine ⟨by decide, ?_⟩
  intro h hn
  exact h.resolve_left hn

end Talmud.ExceptionsFromTheLot
