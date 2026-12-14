import VerifiedTalmud.Catalog
/-! 12a:13. The first flag marks the time after the destruction and the second a Sage. Rabbi Avdimi of Haifa says prophecy was taken from the prophets; after the destruction only Sages keep it. The Gemara reads him as saying that it was not taken from the Sages, so a Sage has prophecy at any time. -/
namespace Talmud.ProphecyLeftWithTheSages
open Catalog

def words : List String := ["אמר", "רבי", "אבדימי", "דמן", "חיפה", "מיום", "שחרב", "בית", "המקדש", "ניטלה", "נבואה", "מן", "הנביאים", "וניתנה", "לחכמים", "אטו", "חכם", "לאו", "נביא", "הוא", "הכי", "קאמר", "אע\"פ", "שניטלה", "מן", "הנביאים", "מן", "החכמים", "לא", "ניטלה"]

abbrev hasProphecy (afterDestruction sage : Bool) := !afterDestruction || sage

def inPassage (p : Person) : Bool :=
  if p = «rebbi-eudaimon-from-haifa» then decide ((words.drop 1).take 4 = ["רבי", "אבדימי", "דמן", "חיפה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rebbi-eudaimon-from-haifa» = true ∧
     (words.drop 9).take 6 = ["ניטלה", "נבואה", "מן", "הנביאים", "וניתנה", "לחכמים"]) ∧
    (hasProphecy true s = s ∧ hasProphecy false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rebbi-eudaimon-from-haifa» = true ∧
     (words.drop 26).take 4 = ["מן", "החכמים", "לא", "ניטלה"]) ∧
    (hasProphecy a true = true ∧ (hasProphecy a false = true ↔ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ProphecyLeftWithTheSages
