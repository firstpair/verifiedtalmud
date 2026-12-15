import VerifiedTalmud.Catalog
/-! 95b:11. Half, a third and a quarter. For a gain of twelve the three alternatives give six, four and three respectively. For any positive multiple of twelve units, the half exceeds the third and the third exceeds the quarter. Multiples of twelve avoid rounding. -/
namespace Talmud.ThreeSharesOfTheEnhancement
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "פפא", "ר'", "שמעון", "אומר", "רואין", "אותה", "כאילו", "היא", "שומא", "אצלו", "בכסף", "למחצה", "לשליש", "ולרביע"]

abbrev share (gain divisor : Nat) := gain / divisor
abbrev support : Person × Person := («shimon-bar-yochai»,«rav-pappa»)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["דרב", "פפא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 2 = ["ר'", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["תניא", "כוותיה", "דרב", "פפא"] ∧
     (words.drop 14).take 3 = ["למחצה", "לשליש", "ולרביע"]) ∧
    (support = («shimon-bar-yochai»,«rav-pappa») ∧ [share 12 2,share 12 3,share 12 4] = [6,4,3]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 7 = ["רואין", "אותה", "כאילו", "היא", "שומא", "אצלו", "בכסף"]) ∧
    (0 < n → share (12*n) 2 > share (12*n) 3 ∧ share (12*n) 3 > share (12*n) 4) := by
  refine ⟨by decide, ?_⟩
  unfold share; omega

end Talmud.ThreeSharesOfTheEnhancement
