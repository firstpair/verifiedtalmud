import VerifiedTalmud.Catalog
/-! 48b:2–3. The first flag marks an acquisition only in order to transfer, the second Rav Naḥman’s view. On the Pumbedita view such an acquisition does not take effect. The first flag marks acquisition in order to transfer, the second acquisition by a cloth. A cloth acquisition is itself made only to transfer, and it works. -/
namespace Talmud.AcquireInOrderToTransfer
open Catalog

def paragraph2 : List String := ["אמרי", "פומבדיתאי", "קני", "על", "מנת", "להקנות", "הוא", "וכל", "קני", "על", "מנת", "להקנות", "לא", "קני"]
def paragraph3 : List String := ["ורב", "נחמן", "אמר", "קני", "דהא", "סודרא", "קני", "על", "מנת", "להקנות", "הוא"]

def words : List String := paragraph2 ++ paragraph3
abbrev acquires (toTransfer nachmanView : Bool) : Bool := !toTransfer || nachmanView
abbrev clothAcquires (toTransfer : Bool) (cloth : Bool) : Bool := cloth || !toTransfer

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 2 = ["ורב", "נחמן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 7).take 7 = ["וכל", "קני", "על", "מנת", "להקנות", "לא", "קני"]) ∧
    (acquires true false = false ∧ acquires false n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 7 = ["דהא", "סודרא", "קני", "על", "מנת", "להקנות", "הוא"]) ∧
    (clothAcquires t true = true ∧ acquires true true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AcquireInOrderToTransfer
