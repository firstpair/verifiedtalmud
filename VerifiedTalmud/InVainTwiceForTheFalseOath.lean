import VerifiedTalmud.Catalog
/-! 3b:3. The numbers count mentions of “in vain” and those needed for the vain oath. It is written twice, so one is spare. The first flag marks a false oath, the second a spare verse. The spare mention teaches that a false oath is punished by lashes. -/
namespace Talmud.InVainTwiceForTheFalseOath
open Catalog

def words : List String := ["אשכחן", "שבועת", "שוא", "שבועת", "שקר", "מנלן", "רבי", "יוחנן", "דידיה", "אמר", "לשוא", "לשוא", "שני", "פעמים", "אם", "אינו", "ענין", "לשבועת", "שוא", "תניהו", "ענין", "לשבועת", "שקר", "דלוקה"]

abbrev spare (mentions needed : Nat) : Nat := mentions - needed
abbrev lashes (falseOath spareVerse : Bool) : Bool := !falseOath || spareVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 4 = ["לשוא", "לשוא", "שני", "פעמים"]) ∧
    (spare 2 1 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 5 = ["תניהו", "ענין", "לשבועת", "שקר", "דלוקה"]) ∧
    (lashes true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InVainTwiceForTheFalseOath
