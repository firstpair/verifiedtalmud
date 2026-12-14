import VerifiedTalmud.Catalog
/-! 44a:13–14. The number is the slave’s value; the fine is up to one hundred times that value. The number is the animal’s value. The fine is up to ten times the value, a tenth of the slave fine for an equal value, which is why the Gemara asks whether one hundred is exact. -/
namespace Talmud.FineForSellingToAGentile
open Catalog

def paragraph13 : List String := ["א\"ר", "יהושע", "בן", "לוי", "המוכר", "עבדו", "לעובד", "כוכבים", "קונסים", "אותו", "עד", "מאה", "בדמיו"]
def paragraph14 : List String := ["דוקא", "או", "לאו", "דוקא", "ת\"ש", "דאמר", "ריש", "לקיש", "המוכר", "בהמה", "גסה", "לעובד", "כוכבים", "קונסים", "אותו", "עד", "עשר'", "בדמיה"]

def words : List String := paragraph13 ++ paragraph14
abbrev slaveFine (value : Nat) : Nat := 100 * value
abbrev animalFine (value : Nat) : Nat := 10 * value

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 0).take 4 = ["א\"ר", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 18).take 3 = ["דאמר", "ריש", "לקיש"]) else
  false

theorem textualCase (v : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 5 = ["קונסים", "אותו", "עד", "מאה", "בדמיו"]) ∧
    (v ≥ 1 → slaveFine v ≥ 100 ∧ slaveFine v > v) := by
  refine ⟨by decide, ?_⟩
  unfold slaveFine
  omega

theorem consequence (v : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 26).take 5 = ["קונסים", "אותו", "עד", "עשר'", "בדמיה"]) ∧
    (animalFine v * 10 = slaveFine v) := by
  refine ⟨by decide, ?_⟩
  unfold animalFine slaveFine
  omega

end Talmud.FineForSellingToAGentile
