import VerifiedTalmud.Catalog
/-! 54a:10. The first flag marks an aim at some act of intercourse, the second that the act reached the yevama. Aiming at a wall is no intercourse at all, so he does not acquire her. An aim at an animal is an aim at intercourse of some kind, so reaching the yevama acquires her. -/
namespace Talmud.LevirateActWithoutIntent
open Catalog

def words : List String := ["אמר", "רבא", "נתכוון", "להטיח", "בכותל", "והטיח", "ביבמתו", "לא", "קנה", "להטיח", "בבהמה", "והטיח", "ביבמה", "קנה", "דהא", "קמכוין", "לשם", "ביאה", "בעולם:"]

abbrev acquires (aimedAtIntercourse reachedYevama : Bool) : Bool := aimedAtIntercourse && reachedYevama

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 3).take 6 = ["להטיח", "בכותל", "והטיח", "ביבמתו", "לא", "קנה"]) ∧
    (acquires false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["להטיח", "בבהמה", "והטיח", "ביבמה", "קנה"]) ∧
    (acquires true true = true ∧ acquires a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LevirateActWithoutIntent
