import VerifiedTalmud.Catalog
/-! 4a:9. Rav Ashi explains Rabban Gamliel’s court through Rabbi Yishmael’s tradition. In this explanation the rule cannot bind in the absence of the Temple, regardless of its other conditions. A comparison with a rule independent of the Temple produces a difference exactly when the other conditions hold and the Temple is absent. -/
namespace Talmud.AdditionalTimeAndTemple
open Catalog

def words : List String := ["אלא", "אמר", "רב", "אשי", "רבן", "גמליאל", "ובית", "דינו", "סברי", "לה", "כרבי", "ישמעאל", "דאמר", "הלכתא", "גמירי", "לה", "וכי", "גמירי", "הלכתא", "בזמן", "שבית", "המקדש", "קיים", "דומיא", "דניסוך", "המים", "אבל", "בזמן", "שאין", "בית", "המקדש", "קיים", "לא:"]

def bindingHere (temple otherConditions : Bool) := temple && otherConditions

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["רב", "אשי"]) else
  if p = «rabban-gamliel» then decide ((words.drop 4).take 2 = ["רבן", "גמליאל"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 11).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 19).take 7 = ["בזמן", "שבית", "המקדש", "קיים", "דומיא", "דניסוך", "המים"] ∧
     (words.drop 26).take 7 = ["אבל", "בזמן", "שאין", "בית", "המקדש", "קיים", "לא:"]) ∧
    (bindingHere false c = false ∧ (bindingHere true c = c)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 3 = ["הלכתא", "גמירי", "לה"] ∧
     (words.drop 23).take 3 = ["דומיא", "דניסוך", "המים"]) ∧
    (bindingHere t c ≠ c ↔ t = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases c <;> decide

end Talmud.AdditionalTimeAndTemple
