import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bekhorot 30b:13-15. Rabbi Yehuda and Rabbi Yose differ over the significance of withholding pure items from scholars.
MODEL: Model an observed refusal explained either by personal slight or by heightened priestly practice. The latter is an alternative to an inference of insult, not proof about motives.
-/
namespace Talmud.PriestlyTrustInterpretation
open Catalog

def test (v : Person) (r c s : Prop) := r ∧ (v=«rabbi-yehudah-b-ilai» ∧ s ∨ v=«rabbi-yose-b-chalafta» ∧ c ∧ ¬s)

def attribution13 : List String := ["אמר", "רבי", "יוחנן", "בימי", "בנו", "של", "רבי", "חנינא", "בן", "אנטיגנוס", "נשנית", "משנה", "זו", "רבי", "יהודה", "ור'", "יוסי", "איסתפק", "להו", "מילתא", "בטהרות", "שדרו", "רבנן", "לגבי", "בנו", "של", "ר'", "חנינא", "בן", "אנטיגנוס", "אזילו", "אמרו", "ליה", "לעיין", "בה", "אשכחוה", "דקא", "טעין", "טהרות", "אותיב", "רבנן", "מדידיה", "לגבייהו", "וקאי", "איהו", "לעיוני", "בה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution13.drop 0).take 4 = ["אמר", "רבי", "יוחנן", "בימי"]) else
  if p = «rabbi-hanina-b-antigonos» then decide ((attribution13.drop 6).take 5 = ["רבי", "חנינא", "בן", "אנטיגנוס", "נשנית"]) else
  false

theorem criterion (r c : Prop) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-hanina-b-antigonos» = true) ∧
    (test «rabbi-yehudah-b-ilai» r c True ∧ test «rabbi-yose-b-chalafta» r c False ↔ r ∧ c) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (r c s : Prop) (h : test «rabbi-yose-b-chalafta» r c s) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-hanina-b-antigonos» = true) ∧
    (¬test «rabbi-yehudah-b-ilai» r c s ∧ test «rabbi-yehudah-b-ilai» r c (¬s)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.PriestlyTrustInterpretation
