import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 117a:9. Yose favors his son’s account against the David attribution by invoking earlier ritual song.
MODEL: Assume those rites required this Hallel and compare proposed dates of first use with two ritual occasions. No historical chronology is proved.
-/
namespace Talmud.HallelChronologyTest
open Catalog

def test (v : Person) (origin passover lulav : Nat) := v=«rabbi-yose-b-chalafta» ∧ origin≤passover ∧ origin≤lulav

def attribution9 : List String := ["הלל", "זה", "מי", "אמרו", "רבי", "יוסי", "אומר", "אלעזר", "בני", "אומר", "משה", "וישראל", "אמרוהו", "בשעה", "שעלו", "מן", "הים", "וחלוקין", "עליו", "חביריו", "לומר", "שדוד", "אמרו", "ונראין", "דבריו", "מדבריהן", "אפשר", "ישראל", "שחטו", "את", "פסחיהן", "ונטלו", "לולביהן", "ולא", "אמרו", "שירה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-yose» then decide ((attribution9.drop 7).take 2 = ["אלעזר", "בני"]) else
  if p = «moses» then decide ((attribution9.drop 10).take 1 = ["משה"]) else
  if p = «king-david» then decide ((attribution9.drop 21).take 1 = ["שדוד"]) else
  false

theorem criterion (o p l : Nat) :
    (participant «rabbi-elazar-b-yose» = true ∧
     participant «moses» = true ∧
     participant «king-david» = true) ∧
    (test «rabbi-yose-b-chalafta» o p l ↔ o≤min p l) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b p l : Nat) (_h : test «rabbi-yose-b-chalafta» a p l) (_k : ¬test «rabbi-yose-b-chalafta» b p l) :
    (participant «rabbi-elazar-b-yose» = true ∧
     participant «moses» = true ∧
     participant «king-david» = true) ∧
    (a<b ∧ (p<b ∨ l<b)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.HallelChronologyTest
