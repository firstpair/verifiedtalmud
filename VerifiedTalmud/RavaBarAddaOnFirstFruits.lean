import VerifiedTalmud.Catalog
/-! 18b:15. Rava bar Adda reports in Rabbi Yitzḥak’s name: two links. Rava bar Adda has no catalog entry, so only Rabbi Yitzḥak is named. The ruling about first fruits is Rabbi Yitzḥak’s. -/
namespace Talmud.RavaBarAddaOnFirstFruits
open Catalog

def words : List String := ["אמר", "רבא", "בר", "אדא", "אמר", "ר'", "יצחק", "בכורים"]

abbrev sources : List Person := [«rabbi-yitzhak»]
abbrev links : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 6).take 1 = ["יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 4 = ["אמר", "רבא", "בר", "אדא"]) ∧
    (links = 2 ∧ sources.length + 1 = links) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 7).take 1 = ["בכורים"]) ∧
    (sources = [«rabbi-yitzhak»]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaBarAddaOnFirstFruits
