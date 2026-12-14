import VerifiedTalmud.Catalog
/-! 15a:2. A true flag denotes a pouch for seeds and a false flag a pouch for coins. Rav Ashi exempts both because they are not worn for warmth. -/
namespace Talmud.MoneyPouchMixture
open Catalog

def words : List String := ["אמר", "רב", "פפא", "ערדלין", "אין", "בהן", "משום", "כלאים", "אמר", "רבא", "הני", "צררי", "דפשיטי", "אין", "בהם", "משום", "כלאים", "דבזרני", "יש", "בהם", "משום", "כלאים", "רב", "אשי", "אמר", "אחד", "זה", "ואחד", "זה", "אין", "בהן", "משום", "כלאים", "לפי", "שאין", "דרך", "חמום", "בכך:"]

abbrev ravaView (seeds : Bool) := seeds
abbrev ashiView (_seeds : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  if p = «rava» then decide ((words.drop 9).take 1 = ["רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 23).take 1 = ["אשי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 12 = ["הני", "צררי", "דפשיטי", "אין", "בהם", "משום", "כלאים", "דבזרני", "יש", "בהם", "משום", "כלאים"]) ∧
    (ravaView s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 25).take 8 = ["אחד", "זה", "ואחד", "זה", "אין", "בהן", "משום", "כלאים"]) ∧
    (ravaView s ≠ ashiView s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MoneyPouchMixture
