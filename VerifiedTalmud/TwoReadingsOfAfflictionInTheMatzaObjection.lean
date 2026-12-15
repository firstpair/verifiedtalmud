import VerifiedTalmud.Catalog
/-! 38b:5–6. Fix the joy requirement of the sacrificial breads. Vary the separate poverty condition without deciding overall eligibility. The reply interprets the word as poverty. Other possible grounds of exclusion are outside this test. -/
namespace Talmud.TwoReadingsOfAfflictionInTheMatzaObjection
open Catalog

def paragraph5 : List String := ["ותיפוק", "ליה", "מלחם", "עוני", "מי", "שנאכל", "באנינות", "יצא", "זה", "שאינו", "נאכל", "באנינות", "אלא", "בשמחה"]
def paragraph6 : List String := ["סבר", "לה", "כר'", "עקיבא", "דאמר", "עני", "כתיב"]

def words : List String := paragraph5 ++ paragraph6
abbrev teacher := «rabbi-akiva»
abbrev passes (akiva poor permittedInMourning : Bool) := if akiva then poor else permittedInMourning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 16).take 2 = ["כר'", "עקיבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["ותיפוק", "ליה", "מלחם", "עוני"] ∧
     (words.drop 7).take 7 = ["יצא", "זה", "שאינו", "נאכל", "באנינות", "אלא", "בשמחה"]) ∧
    (passes false p false ≠ passes true p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 7 = ["סבר", "לה", "כר'", "עקיבא", "דאמר", "עני", "כתיב"]) ∧
    (teacher = «rabbi-akiva» ∧ passes true p true = passes true p false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoReadingsOfAfflictionInTheMatzaObjection
