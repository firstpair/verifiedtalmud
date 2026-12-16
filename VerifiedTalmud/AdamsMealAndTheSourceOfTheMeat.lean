import VerifiedTalmud.Catalog
/-! 59b:22. Grant the meal described by Yehuda ben Teima. The reply places heavenly meat outside the contested class. Hold the reply’s classification fixed. Varying the fact of service alone cannot yield the proposed counterexample. -/
namespace Talmud.AdamsMealAndTheSourceOfTheMeat
open Catalog

def words : List String := ["מיתיבי", "היה", "ר'", "יהודה", "בן", "תימא", "אומר", "אדם", "הראשון", "מיסב", "בגן", "עדן", "היה", "והיו", "מלאכי", "השרת", "צולין", "לו", "בשר", "ומסננין", "לו", "יין", "הציץ", "בו", "נחש", "וראה", "בכבודו", "ונתקנא", "בו", "התם", "בבשר", "היורד", "מן", "השמים"]

abbrev challenges104 (served heavenly : Bool) := served && !heavenly

def inPassage (p : Person) : Bool :=
  if p = «yehudah-b-tema» then decide ((words.drop 2).take 4 = ["ר'", "יהודה", "בן", "תימא"]) else
  if p = «adam» then decide ((words.drop 7).take 2 = ["אדם", "הראשון"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «yehudah-b-tema» = true ∧
     inPassage «adam» = true ∧
     (words.drop 7).take 6 = ["אדם", "הראשון", "מיסב", "בגן", "עדן", "היה"] ∧
     (words.drop 16).take 3 = ["צולין", "לו", "בשר"] ∧
     (words.drop 29).take 5 = ["התם", "בבשר", "היורד", "מן", "השמים"]) ∧
    (challenges104 true h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «yehudah-b-tema» = true ∧
     inPassage «adam» = true ∧
     (words.drop 16).take 3 = ["צולין", "לו", "בשר"] ∧
     (words.drop 29).take 5 = ["התם", "בבשר", "היורד", "מן", "השמים"]) ∧
    (challenges104 s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AdamsMealAndTheSourceOfTheMeat
