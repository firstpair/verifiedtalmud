import VerifiedTalmud.Catalog
/-! 102b:17–19. Compare the objection to Eliezer with the proposed split between Yehuda and the Sages for a knot in the Temple. Limit the comparison to an actual knot. The question about Yehuda’s underlying authority remains open. -/
namespace Talmud.BrokenStringAndTheProposedAttributions
open Catalog

def paragraph17 : List String := ["אי", "רבי", "אליעזר", "אפילו", "לכתחילה", "נמי"]
def paragraph18 : List String := ["אלא", "לא", "קשיא", "הא", "רבי", "יהודה", "והא", "רבנן"]
def paragraph19 : List String := ["ורבי", "יהודה", "אליבא", "דמאן"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
inductive View where | eliezer | yehuda | sages deriving DecidableEq
abbrev teachers := [«rabbi-eliezer-b-hyrcanus»,«rabbi-yehudah-b-ilai»]
abbrev knot (v : View) (broken : Bool) := v == .eliezer || (v == .yehuda && broken)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (v : View) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["אי", "רבי", "אליעזר", "אפילו", "לכתחילה", "נמי"] ∧
     (words.drop 9).take 5 = ["הא", "רבי", "יהודה", "והא", "רבנן"]) ∧
    (teachers.Nodup ∧ (knot v true ≠ knot v false ↔ v = .yehuda)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 5 = ["הא", "רבי", "יהודה", "והא", "רבנן"] ∧
     (words.drop 14).take 4 = ["ורבי", "יהודה", "אליבא", "דמאן"]) ∧
    (knot .yehuda b ≠ knot .sages b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BrokenStringAndTheProposedAttributions
