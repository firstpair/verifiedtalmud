import VerifiedTalmud.Catalog
/-! 63a:15. The flag says whether the vav is there. Destruction. -/
namespace Talmud.TheVavOfHeelukha
open Catalog

def words : List String := ["א\"ר", "יוחנן", "אלמלא", "וי\"ו", "שבהעלוך", "נתחייבו", "רשעיהם", "של", "ישראל", "כלייה"]

abbrev destroyed3587 (vav : Bool) : Bool := !vav

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 3 = ["אלמלא", "וי\"ו", "שבהעלוך"]) ∧
    (destroyed3587 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 5 = ["נתחייבו", "רשעיהם", "של", "ישראל", "כלייה"]) ∧
    (destroyed3587 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheVavOfHeelukha
