import VerifiedTalmud.Catalog
/-! 66b:6–7. Three: the donkey feared, saw and turned aside. First flag: the ear is soft and malleable (the baraita’s reading); second: the kernel is full (the school of Rabbi Yishmael, taken as rabbi-yishmael-b-elisha). Fresh omer grain satisfies both readings. -/
namespace Talmud.KarmelAFullKernel
open Catalog

def paragraph6 : List String := ["ואומר", "(במדבר", "כב,", "לב)", "כי", "ירט", "הדרך", "לנגדי", "יראתה", "ראתה", "נטתה"]
def paragraph7 : List String := ["דבי", "רבי", "ישמעאל", "תנא", "כרמל", "כר", "מל:"]

def words : List String := paragraph6 ++ paragraph7
abbrev yaratParts : Nat := 3
abbrev freshEar (soft fullKernel : Bool) : Bool := soft && fullKernel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 12).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 8).take 3 = ["יראתה", "ראתה", "נטתה"]) ∧
    (yaratParts = 3 ∧ (k + 1 = yaratParts → k = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold yaratParts
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 3 = ["כרמל", "כר", "מל:"]) ∧
    (freshEar true true = true ∧ freshEar s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.KarmelAFullKernel
