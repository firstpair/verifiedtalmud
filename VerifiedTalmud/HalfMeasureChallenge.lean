import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 7b:22. The objection cites the dispute over sanctification in halves and Rabbi Elazar’s argument from the form of service.
MODEL: Test the proposed transfer of partial sanctification from one service to another. This records the challenge, not a final rule for blood.
-/
namespace Talmud.HalfMeasureChallenge
open Catalog

def test (v : Person) (whole servedInHalves : Prop) := whole ∨ (v=«rabbi-elazar-b-pedat» ∧ servedInHalves)

def attribution22 : List String := ["ומי", "אמר", "רבי", "אלעזר", "הכי", "והא", "איתמר", "חביתי", "כהן", "גדול", "רבי", "יוחנן", "אמר", "אינה", "קדושה", "לחצאין", "רבי", "אלעזר", "אמר", "מתוך", "שקרבה", "לחצאין", "קדושה", "לחצאין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution22.drop 10).take 4 = ["רבי", "יוחנן", "אמר", "אינה"]) else
  false

theorem difference (w s : Prop) :
    test «rabbi-elazar-b-pedat» w s ∧ ¬test «rabbi-yochanan-b-napacha» w s ↔ ¬w ∧ s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem transfer (x y : Prop) :
    (participant «rabbi-yochanan-b-napacha» = true) ∧
    ((∀ w, test «rabbi-elazar-b-pedat» w x → test «rabbi-elazar-b-pedat» w y) ↔ (x → y)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h; simpa [test] using h False
  · intro h w; simp [test]; grind

end Talmud.HalfMeasureChallenge
