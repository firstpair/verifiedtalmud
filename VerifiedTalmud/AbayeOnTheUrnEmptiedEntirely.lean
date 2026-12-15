import VerifiedTalmud.Catalog
/-! 41b:1. The first flag is Rabbi Shimon’s view, the second that one intends to harden the metal. An unintended result is permitted. The Gemara cites the Tanna Rabbi Shimon, taken to be Rabbi Shimon bar Yoḥai. The first flag says the urn was emptied entirely, the second that it is hot. The mishna speaks of an urn emptied entirely, not one emptied only of its water. -/
namespace Talmud.AbayeOnTheUrnEmptiedEntirely
open Catalog

def words : List String := ["והלא", "מצרף", "ר'", "שמעון", "היא", "דאמר.", "דבר", "שאין", "מתכוין", "מותר", "מתקיף", "לה", "אביי", "מידי", "מיחם", "שפינה", "ממנו", "מים", "קתני", "מיחם", "שפינהו", "קתני"]

abbrev mayAddWater (simeonView intendsHarden : Bool) : Bool := simeonView && !intendsHarden
abbrev hardeningConcern (emptiedEntirely hot : Bool) : Bool := emptiedEntirely && hot

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["שמעון"]) else
  if p = «abaye» then decide ((words.drop 12).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 4 = ["דבר", "שאין", "מתכוין", "מותר"]) ∧
    (mayAddWater true false = true ∧ mayAddWater s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 19).take 3 = ["מיחם", "שפינהו", "קתני"]) ∧
    (hardeningConcern false h = false ∧ hardeningConcern true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AbayeOnTheUrnEmptiedEntirely
