import VerifiedTalmud.Catalog
/-! 106a:15. Rabba bar bar Ḥana watched Rabbi Ammi and Rabbi Asi eat fruit but received none. Of the three people named, two were diners. At one individual recitation per diner there are two recitations. Including the observer would overcount by one. -/
namespace Talmud.FruitBasketAndTwoDiners
open Catalog

def words : List String := ["אמר", "רבה", "בר", "בר", "חנה", "הוה", "קאימנא", "קמיה", "דרבי", "אמי", "ורבי", "אסי", "אייתו", "לקמייהו", "כלכלה", "דפירי", "ואכלו", "ולא", "משו", "ידייהו", "ולא", "יהבו", "לי", "מידי", "ובריך", "חד", "חד", "לחודיה", "שמע", "מינה", "תלת", "שמע", "מינה", "אין", "נטילת", "ידים", "לפירות", "וש\"מ", "אין", "מזמנין", "על", "הפירות", "ושמע", "מינה", "שנים", "שאכלו", "מצוה", "ליחלק"]

def diners (present excluded : Nat) := present - excluded

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 8).take 2 = ["דרבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 10).take 2 = ["ורבי", "אסי"]) else
  false

theorem textualCase (p e : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 8).take 4 = ["דרבי", "אמי", "ורבי", "אסי"] ∧
     (words.drop 20).take 4 = ["ולא", "יהבו", "לי", "מידי"] ∧
     (words.drop 44).take 4 = ["שנים", "שאכלו", "מצוה", "ליחלק"]) ∧
    (p = 3 → e = 1 → diners p e = 2) := by
  refine ⟨by decide, ?_⟩
  unfold diners
  omega

theorem consequence (p e b : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 24).take 4 = ["ובריך", "חד", "חד", "לחודיה"] ∧
     (words.drop 44).take 4 = ["שנים", "שאכלו", "מצוה", "ליחלק"]) ∧
    (p = 3 → e = 1 → b = diners p e → b+1 = p ∧ b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold diners
  omega

end Talmud.FruitBasketAndTwoDiners
