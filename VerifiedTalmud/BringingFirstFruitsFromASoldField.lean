import VerifiedTalmud.Catalog
/-! 47b:7–10. The first flag marks ownership of the land and the second treating produce rights as ownership. Rabbi Yoḥanan says he brings and reads; Reish Lakish says he brings without reading. The first flag marks the wife’s first fruits and the second that the verse and your household includes them. Reish Lakish answers that the verse is the reason. -/
namespace Talmud.BringingFirstFruitsFromASoldField
open Catalog

def paragraph7 : List String := ["איתמר", "המוכר", "שדהו", "לפירות", "ר'", "יוחנן", "אמר", "מביא", "וקורא", "ריש", "לקיש", "אמר", "מביא", "ואינו", "קורא"]
def paragraph8 : List String := ["רבי", "יוחנן", "אמר", "מביא", "וקורא", "קנין", "פירות", "כקנין", "הגוף", "דמי", "ר\"ל", "אמר", "מביא", "ואינו", "קורא", "קנין", "פירות", "לאו", "כקנין", "הגוף", "דמי"]
def paragraph9 : List String := ["איתיביה", "ר'", "יוחנן", "לר\"ל", "(דברים", "כו,", "יא)", "ולביתך", "מלמד", "שאדם", "מביא", "ביכורי", "אשתו", "וקורא"]
def paragraph10 : List String := ["א\"ל", "שאני", "התם", "דכתיב", "ולביתך"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev reads (ownsLand usufructLikeOwnership : Bool) := ownsLand || usufructLikeOwnership
abbrev readsForWife (wifesFruits verseIncludes : Bool) := !wifesFruits || verseIncludes

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 15).take 4 = ["רבי", "יוחנן", "אמר", "מביא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 3 = ["ריש", "לקיש", "אמר"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 5 = ["קנין", "פירות", "כקנין", "הגוף", "דמי"]) ∧
    (reads false u = u ∧ reads true u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 44).take 6 = ["מלמד", "שאדם", "מביא", "ביכורי", "אשתו", "וקורא"]) ∧
    (readsForWife true v = v ∧ readsForWife false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BringingFirstFruitsFromASoldField
