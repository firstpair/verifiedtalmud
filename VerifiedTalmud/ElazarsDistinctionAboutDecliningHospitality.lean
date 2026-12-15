import VerifiedTalmud.Catalog
/-! 87a:1. Model Rabbi Elazar’s interpretation as permission to decline the lesser host and a prohibition on declining the greater one. Permission to decline is not an obligation. Acceptance remains consistent with either status. -/
namespace Talmud.ElazarsDistinctionAboutDecliningHospitality
open Catalog

def words : List String := ["(בראשית", "יט,", "ג)", "ויפצר", "בם", "מאד", "א\"ר", "אלעזר", "מכאן", "שמסרבין", "לקטן", "ואין", "מסרבין", "לגדול"]

abbrev fits76 (great declined : Bool) := great = true → declined = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 7).take 1 = ["אלעזר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 11 = ["ויפצר", "בם", "מאד", "א\"ר", "אלעזר", "מכאן", "שמסרבין", "לקטן", "ואין", "מסרבין", "לגדול"]) ∧
    (fits76 g true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 6 = ["מכאן", "שמסרבין", "לקטן", "ואין", "מסרבין", "לגדול"]) ∧
    (fits76 g false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ElazarsDistinctionAboutDecliningHospitality
