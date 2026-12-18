import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 31a:1–2. For wood available before the festival, vary enclosure and collection only. -/
namespace Talmud.KindlingOverlap
open Catalog

def mishnah (inside piled : Bool) := inside = true ∨ piled = true
def report (p : Person) (inside piled : Bool) := p = «shmuel-(amora)» ∧ inside = true ∧ piled = true
def attribution1 : List String := ["מתני׳", "מביאין", "עצים", "מן", "השדה", "מן", "המכונס", "ומן", "הקרפף", "אפי'", "מן", "המפוזר", "איזהו", "קרפף", "כל", "שסמוך", "לעיר", "דברי", "ר'", "יהודה", "ר'", "יוסי", "אומר", "כל", "שנכנסין", "לו", "בפותחת", "ואפילו", "בתוך", "תחום", "שבת:"]
def attribution2 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "שמואל", "אין", "מביאין", "עצים", "אלא", "מן", "המכונסין", "שבקרפף", "והא", "אנן", "תנן", "מן", "הקרפף", "ואפילו", "מן", "המפוזרים", "מתניתין", "יחידאה", "היא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution1.drop 18).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution1.drop 20).take 2 = ["ר'", "יוסי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution2.drop 2).take 2 = ["רב", "יהודה"]) else
  false

theorem inclusion (a b : Bool) (h : report «shmuel-(amora)» a b) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (mishnah a b) := by
  refine ⟨by decide, ?_⟩
  exact Or.inl h.2.1
theorem strict (a b : Bool) : (participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    ((mishnah a b ∧ ¬ report «shmuel-(amora)» a b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> simp [mishnah,report]

end Talmud.KindlingOverlap
