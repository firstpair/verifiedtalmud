import VerifiedTalmud.Catalog
/-! 40a:7. Report of the ruling in the name of Rav. Preserve Adda bar Ahava’s slot without deciding which of the catalog entries it is. Read from reporter back to source. -/
namespace Talmud.ElderChain
open Catalog

def chainWords : List String := ["א\"ר", "זירא", "אמר", "רבה", "בר", "שילא", "אמר", "רב", "המנונא", "סבא", "א\"ר", "אדא", "בר", "אהבה", "אמר", "רב"]

def path : List (Option Person) := [some «rav-zera»,some «rabba-bar-sheila»,some «rav-hamnuna-(i)»,none,some «rav»]
theorem uniqueCut (a b : List (Option Person)) (h : path = a ++ some «rav-hamnuna-(i)» :: b) :
    a = [some «rav-zera»,some «rabba-bar-sheila»] ∧ b = [none,some «rav»] := by
  have := congrArg List.length h
  simp [path] at this
  have n1 : some «rav-zera» ≠ some «rav-hamnuna-(i)» := by decide
  have n2 : some «rabba-bar-sheila» ≠ some «rav-hamnuna-(i)» := by decide
  have n3 : some «rav» ≠ some «rav-hamnuna-(i)» := by decide
  unfold path at h
  cases a with
  | nil => simp [n1] at h
  | cons x xs =>
    cases xs with
    | nil => simp [n2] at h
    | cons y ys =>
      cases ys with
      | nil => simp at h; simp [← h.1,← h.2.1,← h.2.2]
      | cons z zs =>
        cases zs with
        | nil => simp at h
        | cons w ws => cases ws <;> simp [n3] at h
theorem elision : path.filterMap id = [«rav-zera»,«rabba-bar-sheila»,«rav-hamnuna-(i)»,«rav»] ∧
    path[3]? = some none ∧ path[4]? = some (some «rav») := by decide
theorem noShortcut (a b : List (Option Person)) :
    path ≠ a ++ some «rav-hamnuna-(i)» :: some «rav» :: b := by
  intro h; have := (uniqueCut a _ h).2; simp at this

end Talmud.ElderChain
