import VerifiedTalmud.Catalog
/-! 157b:1. The flag says whether one follows Rabbi Meir. One can transfer what does not yet exist. -/
namespace Talmud.TransferBeforeItExists
open Catalog

def words : List String := ["אלא", "הא", "מני", "ר'", "מאיר", "היא", "דאמר", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם"]

abbrev transfers2721 (meir : Bool) : Bool := meir

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 3 = ["ר'", "מאיר", "היא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 6 = ["אלא", "הא", "מני", "ר'", "מאיר", "היא"]) ∧
    (transfers2721 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 7 = ["דאמר", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם"]) ∧
    (transfers2721 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TransferBeforeItExists
