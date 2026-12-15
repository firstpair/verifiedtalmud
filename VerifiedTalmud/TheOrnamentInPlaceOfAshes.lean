import VerifiedTalmud.Catalog
/-! 16a:1. Read the two words on either side of the substitution marker in the transmitted order. Retain punctuation. Use numbers as location labels. Assume replacement at the same site and identify the ornament with head tefillin as in the aligned explanation. -/
namespace Talmud.TheOrnamentInPlaceOfAshes
open Catalog

def words : List String := ["למתבייש", "מאחרים", "והיכא", "מנח", "להו", "אמר", "רבי", "יצחק", "במקום", "תפילין", "שנאמר", "(ישעיהו", "סא,", "ג)", "לשום", "לאבילי", "ציון", "לתת", "להם", "פאר", "תחת", "אפר:"]

abbrev replacement := (words[19]!,words[21]!)
abbrev atSite (ornament ashes tefillin : Nat) := ornament = ashes ∧ ornament = tefillin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 5).take 3 = ["אמר", "רבי", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 17).take 5 = ["לתת", "להם", "פאר", "תחת", "אפר:"]) ∧
    (replacement = ("פאר","אפר:") ∧ words[20]! = "תחת") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o a t : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 8).take 2 = ["במקום", "תפילין"] ∧
     (words.drop 19).take 3 = ["פאר", "תחת", "אפר:"]) ∧
    (atSite o a t → a = t) := by
  refine ⟨by decide, ?_⟩
  unfold atSite; omega

end Talmud.TheOrnamentInPlaceOfAshes
