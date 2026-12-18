import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12b:5–6. The first flag marks a better claim available to him (that he did not complete the act), the second that he denies. He could have said that his vow was dissolved, so his denial is believed; without such a claim it would not be. -/
namespace Talmud.MeirConcedesOnBetterClaims
open Catalog

def paragraph5 : List String := ["אמר", "ר\"ל", "מודה", "ר\"מ", "לחכמים", "שאם", "אמרו", "לו", "שנים", "בעלת", "שפחה", "חרופה", "והוא", "אומר", "לא", "בעלתי", "מהימן", "דאי", "בעי", "אמר", "להון", "לא", "גמרתי", "ביאתי"]
def paragraph6 : List String := ["אמר", "רב", "ששת", "מודה", "ר\"מ", "לחכמים", "בנזיר", "טמא", "שאמרו", "לו", "שנים", "נטמאת", "והוא", "אומר", "לא", "נטמאתי", "פטור", "דאי", "בעי", "אמר", "נשאלתי", "על", "נזירי"]

def words : List String := paragraph5 ++ paragraph6
abbrev believedDenial (betterClaimAvailable denies : Bool) := betterClaimAvailable && denies

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 24).take 3 = ["אמר", "רב", "ששת"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((paragraph5.drop 1).take 1 = ["ר\"ל"]) else
  if p = «rabbi-meir» then decide ((paragraph5.drop 3).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (b d : Bool) :
    (participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-meir» = true) ∧
    ((inPassage «rav-sheshet» = true ∧
     (words.drop 17).take 7 = ["דאי", "בעי", "אמר", "להון", "לא", "גמרתי", "ביאתי"]) ∧
    (believedDenial b d = true ↔ (b = true ∧ d = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence  :
    (participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-meir» = true) ∧
    ((inPassage «rav-sheshet» = true ∧
     (words.drop 41).take 6 = ["דאי", "בעי", "אמר", "נשאלתי", "על", "נזירי"]) ∧
    (believedDenial true true = true ∧ believedDenial false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeirConcedesOnBetterClaims
