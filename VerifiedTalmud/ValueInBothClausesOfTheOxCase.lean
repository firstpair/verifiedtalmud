import VerifiedTalmud.Catalog
/-! 43a:11–14. Rabba interprets the first payment as value rather than ransom. Both proposed replies preserve this interpretation. Rabba declines the forced distinction between value and fine. Both clauses concern value even though the effect of admission differs. -/
namespace Talmud.ValueInBothClausesOfTheOxCase
open Catalog

def paragraph11 : List String := ["איתיביה", "אביי", "המית", "שורי", "את", "פלוני", "או", "שורו", "של", "פלוני", "ה\"ז", "משלם", "ע\"פ", "עצמו", "מאי", "לאו", "כופר"]
def paragraph12 : List String := ["לא", "דמים"]
def paragraph13 : List String := ["אי", "דמים", "אימא", "סיפא", "המית", "שורי", "את", "עבדו", "של", "פלוני", "אינו", "משלם", "על", "פי", "עצמו", "ואי", "דמים", "אמאי", "לא"]
def paragraph14 : List String := ["אמר", "ליה", "יכילנא", "לשנויי", "לך", "רישא", "דמים", "וסיפא", "קנס", "מיהו", "שנוייא", "דחיקא", "לא", "משנינא", "לך", "אידי", "ואידי", "דמים"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev readings276 (forced : Bool) := ("value", if forced then "fine" else "value")

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["איתיביה", "אביי"] ∧
     (words.drop 14).take 3 = ["מאי", "לאו", "כופר"] ∧
     (words.drop 17).take 2 = ["לא", "דמים"]) ∧
    ((readings276 true).1 = "value" ∧ (readings276 false).1 ≠ "ransom") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 43).take 4 = ["רישא", "דמים", "וסיפא", "קנס"] ∧
     (words.drop 48).take 8 = ["שנוייא", "דחיקא", "לא", "משנינא", "לך", "אידי", "ואידי", "דמים"]) ∧
    ((readings276 f).1 = (readings276 f).2 ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ValueInBothClausesOfTheOxCase
