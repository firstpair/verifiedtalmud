import VerifiedTalmud.Catalog
/-! 63b:1. Rav Yehuda was teaching his son Rav Yitzḥak the verse “more bitter than death the woman”. Asked “for example, whom?”, Rav Yehuda answered “your mother”, though the Gemara goes on to say she was easily angered but appeased. -/
namespace Talmud.BitterThanDeathLikeYourMother
open Catalog

def words : List String := ["מן", "החטא", "מקרי", "ליה", "רב", "יהודה", "לרב", "יצחק", "בריה", "(קהלת", "ז,", "כו)", "ומוצא", "אני", "מר", "ממות", "את", "האשה", "א\"ל", "כגון", "מאן", "כגון", "אמך"]

abbrev teaches (p q : Person) : Bool := decide (p = «rav-yehudah-b-yechezkel») && decide (q = «rav-yitzhak-b-rav-yehudah»)
abbrev exampleFor (asker answerer : Person) : String := if asker = «rav-yitzhak-b-rav-yehudah» ∧ answerer = «rav-yehudah-b-yechezkel» then "your mother" else "none"

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 2 = ["רב", "יהודה"]) else
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((words.drop 6).take 3 = ["לרב", "יצחק", "בריה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (words.drop 2).take 7 = ["מקרי", "ליה", "רב", "יהודה", "לרב", "יצחק", "בריה"]) ∧
    (teaches «rav-yehudah-b-yechezkel» «rav-yitzhak-b-rav-yehudah» = true ∧ ∀ p q : Person, teaches p q = true → p = «rav-yehudah-b-yechezkel») := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro p q h
  simp [teaches] at h
  exact h.1

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     (words.drop 19).take 4 = ["כגון", "מאן", "כגון", "אמך"]) ∧
    (exampleFor «rav-yitzhak-b-rav-yehudah» «rav-yehudah-b-yechezkel» = "your mother" ∧ exampleFor «rav-yehudah-b-yechezkel» «rav-yitzhak-b-rav-yehudah» = "none") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BitterThanDeathLikeYourMother
