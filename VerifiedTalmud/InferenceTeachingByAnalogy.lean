import VerifiedTalmud.Catalog
/-! 50b:8. Strength 1 stands for a verbal analogy, which cannot be learned from a juxtaposition yet teaches by verbal analogy; strength 2 for the a fortiori inference, which can be learned from a juxtaposition. Count the statement of Rabbi Yoḥanan, that of Rami bar Ḥama, and the teaching of the school of Rabbi Yishmael. -/
namespace Talmud.InferenceTeachingByAnalogy
open Catalog

def words : List String := ["דבר", "הלמד", "בקל", "וחומר", "מהו", "שילמד", "בגזירה", "שוה", "קל", "וחומר", "ומה", "גזירה", "שוה", "שאינה", "למידה", "בהיקשא", "מדרבי", "יוחנן", "מלמד", "בגזירה", "שוה", "מדרמי", "בר", "חמא", "קל", "וחומר", "הלמד", "בהיקש", "מדתנא", "דבי", "רבי", "ישמעאל", "אינו", "דין", "שתלמד", "בגז\"ש."]

abbrev canTeach (strength needed : Nat) : Bool := decide (needed ≤ strength)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 2 = ["מדרבי", "יוחנן"]) else
  if p = «rami-b-hama» then decide ((words.drop 21).take 3 = ["מדרמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 32).take 3 = ["אינו", "דין", "שתלמד"]) ∧
    (canTeach 1 1 = true ∧ canTeach 2 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rami-b-hama» = true ∧
     (words.drop 28).take 4 = ["מדתנא", "דבי", "רבי", "ישמעאל"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.InferenceTeachingByAnalogy
