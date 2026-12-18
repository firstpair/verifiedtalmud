import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 40a:7. Report of the ruling in the name of Rav. Preserve Adda bar Ahava’s slot without deciding which of the catalog entries it is. Read from reporter back to source. -/
namespace Talmud.ElderChain
open Catalog

def chainWords : List String := ["א\"ר", "זירא", "אמר", "רבה", "בר", "שילא", "אמר", "רב", "המנונא", "סבא", "א\"ר", "אדא", "בר", "אהבה", "אמר", "רב"]

def path : List (Option Person) := [some «rav-zera»,some «rabba-bar-sheila»,some «rav-hamnuna-(i)»,some «rav-adda-bar-ahava-unspecified»,some «rav»]
def attribution7 : List String := ["א\"ר", "זירא", "אמר", "רבה", "בר", "שילא", "אמר", "רב", "המנונא", "סבא", "א\"ר", "אדא", "בר", "אהבה", "אמר", "רב", "הלכה", "כר'", "אלעזר", "קרי", "רב", "עליה", "דרבי", "אלעזר", "טובינא", "דחכימי:"]

def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution7.drop 11).take 3 = ["אדא", "בר", "אהבה"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((attribution7.drop 17).take 2 = ["כר'", "אלעזר"]) else
  false

theorem uniqueCut (a b : List (Option Person)) (h : path = a ++ some «rav-hamnuna-(i)» :: b) :
    (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rabbi-elazar-b-shamua» = true) ∧
    (a = [some «rav-zera»,some «rabba-bar-sheila»] ∧ b = [some «rav-adda-bar-ahava-unspecified»,some «rav»]) := by
  refine ⟨by decide, ?_⟩
  have := congrArg List.length h
  simp [path] at this
  have n1 : some «rav-zera» ≠ some «rav-hamnuna-(i)» := by decide
  have n2 : some «rabba-bar-sheila» ≠ some «rav-hamnuna-(i)» := by decide
  have n4 : some «rav-adda-bar-ahava-unspecified» ≠ some «rav-hamnuna-(i)» := by decide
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
        | nil => simp [n4] at h
        | cons w ws => cases ws <;> simp [n3] at h
theorem elision : (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rabbi-elazar-b-shamua» = true) ∧
    ((path.filterMap id).erase «rav-adda-bar-ahava-unspecified» = [«rav-zera»,«rabba-bar-sheila»,«rav-hamnuna-(i)»,«rav»] ∧
    path[3]? = some (some «rav-adda-bar-ahava-unspecified») ∧ path[4]? = some (some «rav»)) := by
  refine ⟨by decide, ?_⟩
  decide
theorem noShortcut (a b : List (Option Person)) :
    (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rabbi-elazar-b-shamua» = true) ∧
    (path.take 2 = [some «rav-zera»,some «rabba-bar-sheila»] ∧ path ≠ a ++ some «rav-hamnuna-(i)» :: some «rav» :: b) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro h; have rest := (uniqueCut a _ h).2.2; have diff : «rav» ≠ «rav-adda-bar-ahava-unspecified» := by decide
  simp [diff] at rest

end Talmud.ElderChain
