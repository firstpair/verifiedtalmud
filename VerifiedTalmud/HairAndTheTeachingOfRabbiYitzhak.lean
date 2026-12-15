import VerifiedTalmud.Catalog
/-! 6a:11–12. “His flesh” includes what is attached to his flesh, namely his hair; the flag marks what is attached to the flesh. It comes for the teaching of Rabbi Yitzḥak; anyone the model marks as cited is he. -/
namespace Talmud.HairAndTheTeachingOfRabbiYitzhak
open Catalog

def paragraph11 : List String := ["שערו", "נמי", "דאורייתא", "נינהו", "דכתיב", "ורחץ", "את", "בשרו", "במים", "את", "הטפל", "לבשרו", "ומאי", "ניהו", "שערו"]
def paragraph12 : List String := ["כי", "אתאי", "הלכתא", "לכדרבי", "יצחק", "דאמר", "רבי", "יצחק"]

def words : List String := paragraph11 ++ paragraph12
abbrev torahLevel (attachedToFlesh : Bool) : Bool := attachedToFlesh
abbrev cited (p : Person) : Bool := decide (p = «rabbi-yitzhak»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 20).take 3 = ["דאמר", "רבי", "יצחק"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 9).take 6 = ["את", "הטפל", "לבשרו", "ומאי", "ניהו", "שערו"]) ∧
    (torahLevel true = true ∧ torahLevel false = false ∧ torahLevel h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 15).take 5 = ["כי", "אתאי", "הלכתא", "לכדרבי", "יצחק"]) ∧
    (∀ p : Person, cited p = true → p = «rabbi-yitzhak») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.HairAndTheTeachingOfRabbiYitzhak
