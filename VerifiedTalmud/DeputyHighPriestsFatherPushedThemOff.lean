import VerifiedTalmud.Catalog
/-! 85b:11. The first flag says the animal is blemished, the second that it is pushed off as with the back of the hand. Rabbi Ḥanina the deputy High Priest reports his father’s practice. Same flags. Either the incident itself, or that he pushed them off in an unusual manner. -/
namespace Talmud.DeputyHighPriestsFatherPushedThemOff
open Catalog

def words : List String := ["רבי", "חנינא", "סגן", "הכהנים", "כו':", "מאי", "קמ\"ל", "איבעית", "אימא", "מעשה", "קמ\"ל", "ואיבעית", "אימא", "מאי", "דוחה", "כלאחר", "יד:"]

abbrev rejected (blemished backOfHand : Bool) : Bool := blemished && backOfHand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-segan-hakohanim» then decide ((words.drop 0).take 4 = ["רבי", "חנינא", "סגן", "הכהנים"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 0).take 4 = ["רבי", "חנינא", "סגן", "הכהנים"]) ∧
    (rejected b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 13).take 3 = ["מאי", "דוחה", "כלאחר"]) ∧
    (rejected true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DeputyHighPriestsFatherPushedThemOff
