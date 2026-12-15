import VerifiedTalmud.Catalog
/-! 36b:23. Rabbi Meir, in a baraita, as the English gives for ר״מ. Each tribe claimed to go into the sea first, but only one can be first: of twelve claimants, eleven are disappointed. -/
namespace Talmud.TribesArguingAtTheSea
open Catalog

def words : List String := ["יהודה", "מאי", "היא", "דתניא", "היה", "ר\"מ", "אומר", "כשעמדו", "ישראל", "על", "הים", "היו", "שבטים", "מנצחים", "זה", "עם", "זה", "זה", "אומר", "אני", "יורד", "תחלה", "לים", "וזה", "אומר", "אני", "יורד", "תחלה", "לים", "קפץ"]

abbrev first (count : Nat) : Bool := decide (count = 1)
abbrev claimants (tribes : Nat) : Nat := tribes
abbrev teller : Person := «rabbi-meir»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 7 = ["היה", "ר\"מ", "אומר", "כשעמדו", "ישראל", "על", "הים"]) ∧
    (teller = «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 12 = ["זה", "אומר", "אני", "יורד", "תחלה", "לים", "וזה", "אומר", "אני", "יורד", "תחלה", "לים"]) ∧
    (claimants 12 - 1 = 11 ∧ first 1 = true ∧ first 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TribesArguingAtTheSea
