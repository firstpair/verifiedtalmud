import VerifiedTalmud.IssiWitnesses
import VerifiedTalmud.Catalog

namespace Talmud.IssiLabels
open Catalog
set_option autoImplicit false

open IssiWitnesses

def key : List String := ["הוא","איסי","בן","יהודה"]

theorem split (a b : List (List String)) :
    identifies «issi-b-yehudah» (a ++ b) ↔
    identifies «issi-b-yehudah» a ∨ identifies «issi-b-yehudah» b := by
  simp [identifies]

theorem deletion (a b : List (List String)) (h : pAliases = a ++ key :: b) :
    ¬identifies «issi-b-yehudah» (a ++ b) := by
  have nd := partition.2.2.1
  rw [h,List.nodup_append] at nd
  intro hit
  rcases List.mem_append.mp hit.2 with left | right
  · exact nd.2.2 _ left _ (List.mem_cons_self ..) rfl
  · exact (List.nodup_cons.mp nd.2.1).1 right

theorem order_not_essential (x : List (List String)) (h : x.Perm pAliases) :
    identifies «issi-b-yehudah» x :=
  ⟨rfl,h.mem_iff.mpr positions.1.2⟩

end Talmud.IssiLabels
