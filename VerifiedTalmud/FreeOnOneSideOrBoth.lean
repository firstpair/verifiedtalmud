import VerifiedTalmud.Catalog
/-! 22b:24. Where one analogy is free on one side and another free on both sides, we leave the one-sided one. The numbers are the free sides of each analogy. Rabbi Yishmael holds an analogy free on one side may be used; the difference appears only when both kinds compete. The number counts free sides; the flag marks his view. -/
namespace Talmud.FreeOnOneSideOrBoth
open Catalog

def words : List String := ["ורבי", "ישמעאל", "מאי", "איכא", "בין", "מופנה", "מצד", "אחד", "למופנה", "משני", "צדדין", "נפקא", "מינה", "דהיכא", "דאיכא", "מופנה", "מצד", "אחד", "ומופנה", "משני", "צדדין", "שבקינן", "מופנה", "מצד", "אחד"]

abbrev preferred (sidesA sidesB : Nat) : Nat := max sidesA sidesB
abbrev usable (freeSides : Nat) (yishmael : Bool) : Bool := freeSides ≥ 1 && yishmael

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 2 = ["ורבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 21).take 4 = ["שבקינן", "מופנה", "מצד", "אחד"]) ∧
    (preferred 1 2 = 2 ∧ preferred 2 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 2).take 9 = ["מאי", "איכא", "בין", "מופנה", "מצד", "אחד", "למופנה", "משני", "צדדין"]) ∧
    (usable 1 true = true ∧ usable 0 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FreeOnOneSideOrBoth
