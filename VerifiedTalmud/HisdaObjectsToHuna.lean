import VerifiedTalmud.Catalog
/-! 73a:14. Rav Ḥisda objects to Rav Huna; anyone the model marks as objecting is Rav Ḥisda. If it was slaughtered and it became known that the owners had withdrawn, the offering is unfit; the flags mark the withdrawal and the slaughter. -/
namespace Talmud.HisdaObjectsToHuna
open Catalog

def words : List String := ["איתיביה", "רב", "חסדא", "לרב", "הונא", "שחטו", "ונודע", "שמשכו", "בעלים", "את", "ידם", "וכו'"]

abbrev objects (p : Person) : Bool := decide (p = «rav-chisda»)
abbrev valid (ownersWithdrew slaughtered : Bool) : Bool := !(ownersWithdrew && slaughtered)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["לרב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 5 = ["איתיביה", "רב", "חסדא", "לרב", "הונא"]) ∧
    (∀ p : Person, objects p = true → p = «rav-chisda») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 5).take 6 = ["שחטו", "ונודע", "שמשכו", "בעלים", "את", "ידם"]) ∧
    (valid true true = false ∧ valid false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HisdaObjectsToHuna
