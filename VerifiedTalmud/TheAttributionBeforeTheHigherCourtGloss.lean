import VerifiedTalmud.Catalog
/-! 3a:19. The question is followed by Rabbi Yohanan reporting in Rabbi Meir’s name. The four words of attribution end before the introduction of the verse. The four final words identify the heavenly court. This page stops before completing the inference about the earthly court. -/
namespace Talmud.TheAttributionBeforeTheHigherCourtGloss
open Catalog

def words : List String := ["נשבע", "מנלן", "א\"ר", "יוחנן", "משום", "ר\"מ", "אמר", "קרא", "(שמות", "כ,", "ז)", "כי", "לא", "ינקה", "ה'", "את", "אשר", "ישא", "את", "שמו", "לשוא", "בית", "דין", "של", "מעלה"]

abbrev chain110 := (words.drop 2).take 4
abbrev gloss110 := words.reverse.take 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-meir» then decide ((words.drop 5).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 2 = ["נשבע", "מנלן"] ∧
     (words.drop 2).take 4 = ["א\"ר", "יוחנן", "משום", "ר\"מ"] ∧
     (words.drop 6).take 2 = ["אמר", "קרא"]) ∧
    (words.take 2 ++ chain110 = words.take 6 ∧ chain110.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 3 = ["כי", "לא", "ינקה"] ∧
     (words.drop 18).take 3 = ["את", "שמו", "לשוא"] ∧
     (words.drop 21).take 4 = ["בית", "דין", "של", "מעלה"]) ∧
    (gloss110.reverse = words.drop 21 ∧ words.length = 25) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAttributionBeforeTheHigherCourtGloss
