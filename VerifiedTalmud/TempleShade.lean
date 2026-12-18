import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 26a:2-3. Abaye cites teaching in the Sanctuary’s shade. Rava treats exterior shade as outside the intended function.
MODEL: Test the example as potential evidence about intended but unavoidable benefit. No general permission is inferred.
-/
namespace Talmud.TempleShade
open Catalog

def test (v : Person) (intended unavoidable exterior : Prop) := intended ∧ unavoidable ∧ (v=«abaye» ∨ ¬exterior)

def attribution2 : List String := ["אמר", "אביי", "מנא", "אמינא", "לה", "דתניא", "אמרו", "עליו", "על", "רבן", "יוחנן", "בן", "זכאי", "שהיה", "יושב", "בצילו", "של", "היכל", "ודורש", "כל", "היום", "כולו", "והא", "הכא", "דלא", "אפשר", "ומיכוין", "ושרי"]

def participant (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((attribution2.drop 8).take 5 = ["על", "רבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem undercut (i u e : Prop) :
    (participant «rabban-yochanan-b-zakkai» = true) ∧
    (test «abaye» i u e ∧ ¬test «rava» i u e ↔ i ∧ u ∧ e) := by
  refine ⟨by decide, ?_⟩
  simp [test,«abaye»,«rava»] at * <;> grind

theorem necessary (e : Prop) :
    (participant «rabban-yochanan-b-zakkai» = true) ∧
    ((∀ i u, test «abaye» i u e → test «rava» i u e) ↔ ¬e) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h; have k:=h True True; simpa [test,«abaye»,«rava»] using k
  · intro h i u; simp [test,h]

end Talmud.TempleShade
