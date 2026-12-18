import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 25a:16–17. Distinguish the initial report from the response of the southern colleagues. -/
namespace Talmud.ThreeWaivers
open Catalog

def words : List String := ["וכשבאתי", "אצל", "חבירי", "שבדרום", "על", "שנים", "הודו", "לי", "ועל", "זקן", "ממרא", "לא", "הודו", "לי", "שלא", "ירבו", "מחלוקת", "בישראל"]

inductive Case where | warning | elder | son deriving DecidableEq
def initial (p : Person) : List Case := if p = «rabbi-yoshiah» then [.warning,.elder,.son] else []
def accepted (p : Person) := (initial p).filter (· != .elder)
def attribution16 : List String := ["ת\"ש", "דאמר", "ר'", "יאשיה", "שלשה", "דברים", "סח", "לי", "זעירא", "מאנשי", "ירושלים", "בעל", "שמחל", "על", "קינויו", "קינויו", "מחול", "וזקן", "ממרא", "שרצו", "בית", "דין", "למחול", "לו", "מוחלין", "לו", "ובן", "סורר", "ומורה", "שרצו", "אביו", "ואמו", "למחול", "לו", "מוחלין", "לו"]

def participant (p : Person) : Bool :=
  if p = «zeira-of-jerusalem» then decide ((attribution16.drop 8).take 3 = ["זעירא", "מאנשי", "ירושלים"]) else
  false

theorem difference (c : Case) : (participant «zeira-of-jerusalem» = true) ∧
    ((c ∈ initial «rabbi-yoshiah» ∧ c ∉ accepted «rabbi-yoshiah») ↔ c = .elder) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide
theorem surviving : (participant «zeira-of-jerusalem» = true) ∧
    (accepted «rabbi-yoshiah» = [.warning,.son] ∧ words[5]? = some "שנים" ∧
    words[11]? = some "לא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeWaivers
