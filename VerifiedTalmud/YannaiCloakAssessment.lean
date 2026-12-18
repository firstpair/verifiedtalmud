import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 111a:11. The initial report praises both man and cloak. An adverse assessment of the cloak removes that conjunction even while the judgment on the wearer is retained. The initial judgment entails the favorable assessment of the wearer. That single assessment is compatible with both positions on the cloak. -/
namespace Talmud.YannaiCloakAssessment
open Catalog

def words : List String := ["מיסתמיך", "ואזיל", "רבי", "ינאי", "אכתפא", "דרבי", "שמלאי", "שמעיה", "ואתי", "ר'", "יהודה", "נשיאה", "לאפייהו", "א\"ל", "בר", "אינש", "דאתא", "לקיבלנא", "הוא", "יאי", "וגולתיה", "יאי", "כי", "מטא", "לגביה", "גששה", "אמר", "ליה", "דין", "שיעוריה", "כשק"]

def favorable (person garment : Bool) := person && garment

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 2).take 2 = ["רבי", "ינאי"]) else
  if p = «rabbi-simlai» then decide ((words.drop 5).take 2 = ["דרבי", "שמלאי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «yehuda-nesia-yannai-inheritance» then decide ((words.drop 10).take 2 = ["יהודה", "נשיאה"]) else
  false

theorem textualCase (p : Bool) :
    (participant «yehuda-nesia-yannai-inheritance» = true) ∧
    ((inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-simlai» = true ∧
     (words.drop 0).take 8 = ["מיסתמיך", "ואזיל", "רבי", "ינאי", "אכתפא", "דרבי", "שמלאי", "שמעיה"] ∧
     (words.drop 18).take 4 = ["הוא", "יאי", "וגולתיה", "יאי"] ∧
     (words.drop 28).take 3 = ["דין", "שיעוריה", "כשק"]) ∧
    (favorable p true ≠ favorable p false ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p g : Bool) :
    (participant «yehuda-nesia-yannai-inheritance» = true) ∧
    ((inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-simlai» = true ∧
     (words.drop 18).take 4 = ["הוא", "יאי", "וגולתיה", "יאי"] ∧
     (words.drop 22).take 4 = ["כי", "מטא", "לגביה", "גששה"]) ∧
    ((favorable p g = true → p = true) ∧ favorable true g = g)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases g <;> decide

end Talmud.YannaiCloakAssessment
