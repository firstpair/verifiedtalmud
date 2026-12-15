import VerifiedTalmud.Catalog
/-! 11a:26. By that view a Paschal offering slaughtered for a peace offering in the year is fit, while a peace offering slaughtered on Passover eve for a Paschal offering is unfit, weakening the Paschal offering and strengthening the peace offering. The flag marks the second case. Rabbi Yehoshua, the Tanna Rabbi Yehoshua ben Ḥananya; anyone the model marks as objecting is he. -/
namespace Talmud.YehoshuaOnWeakeningThePaschalOffering
open Catalog

def words : List String := ["אמר", "לו", "רבי", "יהושע", "אם", "כן", "הורעתה", "כח", "פסח", "ונתת", "כח", "בשלמים"]

abbrev fit (peaceOnPassoverEve : Bool) : Bool := !peaceOnPassoverEve
abbrev objects (p : Person) : Bool := decide (p = «rabbi-yehoshua-b-hananyah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 0).take 4 = ["אמר", "לו", "רבי", "יהושע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 6 = ["הורעתה", "כח", "פסח", "ונתת", "כח", "בשלמים"]) ∧
    (fit true = false ∧ fit false = true ∧ fit e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 6 = ["אמר", "לו", "רבי", "יהושע", "אם", "כן"]) ∧
    (∀ p : Person, objects p = true → p = «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.YehoshuaOnWeakeningThePaschalOffering
