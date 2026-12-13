import VerifiedTalmud.Catalog
/-! 108b:7. The admission test described by Rav Ḥisda and the spontaneous-arrival test described by Rabbi Abbahu pick out the same candidate precisely when those signs coincide. If admission is a correct two-sided test for the whole group, then arrival also classifies every member correctly exactly when the two signs agree on every member. -/
namespace Talmud.SelectionsAtTheArk
open Catalog

def words : List String := ["מנא", "ידע", "אמר", "רב", "חסדא", "שהעבירן", "לפני", "התיבה", "כל", "שהתיבה", "קולטתו", "בידוע", "שלא", "נעבדה", "בהם", "עבירה", "וכל", "שאין", "התיבה", "קולטתו", "בידוע", "שנעבדה", "בה", "עבירה", "רבי", "אבהו", "אמר", "מאותן", "הבאין", "מאיליהן"]

def evidence (p : Person) (admitted came : Bool) := if p = «rav-chisda» then admitted else came

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 24).take 2 = ["רבי", "אבהו"]) else
  false

theorem textualCase (a c : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 8).take 8 = ["כל", "שהתיבה", "קולטתו", "בידוע", "שלא", "נעבדה", "בהם", "עבירה"] ∧
     (words.drop 24).take 6 = ["רבי", "אבהו", "אמר", "מאותן", "הבאין", "מאיליהן"]) ∧
    (evidence «rav-chisda» a c = evidence «rabbi-abahu» a c ↔ a = c) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (a c good : Nat → Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 16).take 8 = ["וכל", "שאין", "התיבה", "קולטתו", "בידוע", "שנעבדה", "בה", "עבירה"] ∧
     (words.drop 27).take 3 = ["מאותן", "הבאין", "מאיליהן"]) ∧
    ((∀ x, evidence «rav-chisda» (a x) (c x) = good x) → ((∀ x, evidence «rabbi-abahu» (a x) (c x) = good x) ↔ ∀ x, c x = a x)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have he : a = good := funext h
  subst good
  rfl

end Talmud.SelectionsAtTheArk
