import VerifiedTalmud.Catalog
/-! 9a:22. The first flag marks an offering that may come only from the flock, as the Paschal offering does; the second marks one left over and not offered in its time. Such a leftover is brought as a peace offering. The rule for a leftover Paschal offering already follows from Shmuel’s father’s verse; an offering that may also come from the herd is not covered by it. -/
namespace Talmud.PaschalFromTheFlockAsPeace
open Catalog

def words : List String := ["והא", "מהכא", "נפקא", "מדאבוה", "דשמואל", "נפקא", "דאמר", "אבוה", "דשמואל", "ואם", "מן", "הצאן", "קרבנו", "לזבח", "שלמים", "דבר", "הבא", "מן", "הצאן", "יהא", "לזבח", "שלמים"]

abbrev peaceOffering (onlyFromFlock leftover : Bool) := onlyFromFlock && leftover

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 6).take 3 = ["דאמר", "אבוה", "דשמואל"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 15).take 7 = ["דבר", "הבא", "מן", "הצאן", "יהא", "לזבח", "שלמים"]) ∧
    (peaceOffering true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 0).take 6 = ["והא", "מהכא", "נפקא", "מדאבוה", "דשמואל", "נפקא"]) ∧
    (peaceOffering true true = true ∧ peaceOffering false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaschalFromTheFlockAsPeace
