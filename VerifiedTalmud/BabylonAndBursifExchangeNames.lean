import VerifiedTalmud.Catalog
/-! 36a:6. True denotes the label Babylon and false Bursif. Compare earlier and later names for the same place. Use the same two-way substitution to decode the later label. -/
namespace Talmud.BabylonAndBursifExchangeNames
open Catalog

def words : List String := ["אמר", "רב", "אשי", "אף", "אנו", "נאמר", "בבל", "בורסיף", "בורסיף", "בבל"]

abbrev laterName (babylon : Bool) := !babylon

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 10 = ["אמר", "רב", "אשי", "אף", "אנו", "נאמר", "בבל", "בורסיף", "בורסיף", "בבל"]) ∧
    (laterName b ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 4 = ["בבל", "בורסיף", "בורסיף", "בבל"]) ∧
    (laterName (laterName b) = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BabylonAndBursifExchangeNames
