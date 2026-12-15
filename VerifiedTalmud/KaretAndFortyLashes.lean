import VerifiedTalmud.Catalog
/-! 13b:1. They are included in the forty lashes, according to Rabbi Yishmael; the flags mark a karet sin and his view. Forty lashes, and the statement is Rabbi Yishmael’s (taken as Rabbi Yishmael ben Elisha); the others disagree, so without his view there is no lashing. -/
namespace Talmud.KaretAndFortyLashes
open Catalog

def words : List String := ["ישנו", "בכלל", "מלקות", "ארבעים", "דברי", "רבי", "ישמעאל"]

abbrev lashed (karetSin yishmaelView : Bool) : Bool := karetSin && yishmaelView
abbrev lashesNamed : Nat := 40

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 4).take 3 = ["דברי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 4 = ["ישנו", "בכלל", "מלקות", "ארבעים"]) ∧
    (lashed true true = true ∧ lashed false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 2).take 5 = ["מלקות", "ארבעים", "דברי", "רבי", "ישמעאל"]) ∧
    (lashesNamed = 40 ∧ lashed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KaretAndFortyLashes
