import VerifiedTalmud.Catalog
/-! 59a:11. Ḥananya assigns north and Yosei south for the placement under discussion. The entrance opinions are given in the same speaker order. In each pairing the listed entrance side is opposite the listed placement side. -/
namespace Talmud.TheEntranceAndTheSideInYoma
open Catalog

def words : List String := ["תניא", "חנניא", "אומר", "בצד", "צפוני", "הוא", "נותן", "רבי", "יוסי", "אומר", "בצד", "דרומי", "הוא", "נותן", "במאי", "קמיפלגי", "מר", "סבר", "פיתחא", "בדרום", "קאי", "ומר", "סבר", "פיתחא", "בצפון", "קאי"]

inductive Side where | north | south deriving DecidableEq
abbrev placement (yose : Bool) := if yose then Side.south else Side.north
abbrev entrance (yose : Bool) := if yose then Side.north else Side.south

def inPassage (p : Person) : Bool :=
  if p = «hananyah» then decide ((words.drop 1).take 1 = ["חנניא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «hananyah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 13 = ["חנניא", "אומר", "בצד", "צפוני", "הוא", "נותן", "רבי", "יוסי", "אומר", "בצד", "דרומי", "הוא", "נותן"]) ∧
    (placement false = .north ∧ placement true = .south) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (y : Bool) :
    (inPassage «hananyah» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 16).take 10 = ["מר", "סבר", "פיתחא", "בדרום", "קאי", "ומר", "סבר", "פיתחא", "בצפון", "קאי"]) ∧
    (entrance y ≠ placement y ∧ entrance y = placement (!y)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.TheEntranceAndTheSideInYoma
