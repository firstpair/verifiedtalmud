import VerifiedTalmud.Catalog
/-! 60b:18. Read the promise for each mourner as an implication from mourning to seeing Jerusalem’s joy. The excerpt from Isaiah calls for rejoicing. The forward implication by itself leaves open whether someone who did not mourn might also rejoice. -/
namespace Talmud.MourningAndSharingJerusalemsJoy
open Catalog

def words : List String := ["וכל", "המתאבל", "על", "ירושלים", "זוכה", "ורואה", "בשמחתה", "שנאמר", "(ישעיהו", "סו,", "י)", "שמחו", "את", "ירושלים", "וגו'"]

abbrev promise160 (mourn joy : Bool) := mourn = true → joy = true

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 8).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (m j : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 0).take 7 = ["וכל", "המתאבל", "על", "ירושלים", "זוכה", "ורואה", "בשמחתה"]) ∧
    (¬ promise160 m j ↔ m = true ∧ j = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases j <;> decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     (words.drop 7).take 7 = ["שנאמר", "(ישעיהו", "סו,", "י)", "שמחו", "את", "ירושלים"]) ∧
    (promise160 false true ∧ ¬ promise160 true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MourningAndSharingJerusalemsJoy
