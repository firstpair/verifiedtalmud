import VerifiedTalmud.Catalog
/-! 15a:9–10. Measure both distances along the route from where he stands. Assume the nearest house is no farther than his home. Compare the distance to the nearest house with the distance home on the same route. -/
namespace Talmud.TefillinUntilHome
open Catalog

def paragraph9 : List String := ["אמר", "אביי", "תפלין", "הואיל", "ואתו", "לידן", "נימא", "בהו", "מילתא", "היה", "בא", "בדרך", "ותפלין", "בראשו", "ושקעה", "עליו", "חמה", "מניח", "ידו", "עליהם", "עד", "שמגיע", "לביתו", "היה", "יושב", "בבית", "המדרש", "ותפלין", "בראשו", "וקדש", "עליו", "היום", "מניח", "ידו", "עליהן", "עד", "שמגיע", "לביתו"]
def paragraph10 : List String := ["מתיב", "רב", "הונא", "בריה", "דרב", "איקא", "היה", "בא", "בדרך", "ותפלין", "בראשו", "וקדש", "עליו", "היום", "מניח", "ידו", "עליהן", "עד", "שמגיע", "לבית", "הסמוך", "לחומה", "היה", "יושב", "בבית", "המדרש", "וקדש", "עליו", "היום", "מניח", "ידו", "עליהן", "עד", "שמגיע", "לבית", "הסמוך", "לבית", "המדרש"]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-huna-b-rav-ika» then decide ((words.drop 40).take 4 = ["הונא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase (near home : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna-b-rav-ika» = true ∧
     (words.drop 17).take 6 = ["מניח", "ידו", "עליהם", "עד", "שמגיע", "לביתו"]) ∧
    (near ≤ home → near + (home - near) = home) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (near home : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-huna-b-rav-ika» = true ∧
     (words.drop 55).take 5 = ["עד", "שמגיע", "לבית", "הסמוך", "לחומה"] ∧
     (words.drop 70).take 6 = ["עד", "שמגיע", "לבית", "הסמוך", "לבית", "המדרש"]) ∧
    (near ≤ home → (home - near = 0 ↔ near = home)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TefillinUntilHome
