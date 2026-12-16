import VerifiedTalmud.Catalog
/-! 10b:15. Rabbi Natan’s claim uses the doubled yod. The quoted numeral has a single yod. Insert a yod after the first three letters of the cited form, preserving every remaining letter. -/
namespace Talmud.NatanReadsTheVesselsAsPairs
open Catalog

def words : List String := ["תניא", "ר'", "נתן", "אומר", "שניים", "היו", "שנאמר", "שנים", "אל", "תיקרי", "שנים", "אלא", "שניים"]

abbrev written452 := words[10]?.getD ""
abbrev read452 := words[12]?.getD ""

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 2).take 1 = ["נתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 4).take 4 = ["שניים", "היו", "שנאמר", "שנים"]) ∧
    (words[4]? = some "שניים" ∧ words[7]? = some "שנים") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 8).take 5 = ["אל", "תיקרי", "שנים", "אלא", "שניים"]) ∧
    (written452 = "שנים" ∧ read452 = "שניים" ∧ read452.toList = written452.toList.take 3 ++ "י".toList ++ written452.toList.drop 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NatanReadsTheVesselsAsPairs
