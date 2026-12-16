import VerifiedTalmud.Catalog
/-! 43b:1. Rabbi Yosei HaGelili’s interpretation begins on 43a. In the reply’s case, take repentance together with payment as resolving the personal fault. Keep that question distinct from the history of the house. The next paragraph gives Rabbi Eliezer ben Ya’akov’s distinction. Even after repentance and payment, the original acquisition was by theft. This defeats the proposed identification of the two grounds. -/
namespace Talmud.OriginalAcquisitionAndLaterRepentance
open Catalog

def words : List String := ["מעבירות", "שבידו"]

abbrev grounds905 (stolen repented paid : Bool) := (stolen && !(repented && paid), stolen)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 0).take 2 = ["מעבירות", "שבידו"]) else
  false

theorem textualCase (repaid paid : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 2 = ["מעבירות", "שבידו"]) ∧
    ((grounds905 true repaid paid).1 = false ↔ repaid = true ∧ paid = true) := by
  refine ⟨by decide, ?_⟩
  cases repaid <;> cases paid <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 0).take 2 = ["מעבירות", "שבידו"]) ∧
    (grounds905 true true true = (false,true) ∧ grounds905 true true true ≠ grounds905 false true true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OriginalAcquisitionAndLaterRepentance
