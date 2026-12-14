import VerifiedTalmud.Catalog
/-! 19b:17–18. Take ten for the assessment of a valuation vow and three for that of damages. The first flag is set because both assessments are by ten. The second flag is whether his value stayed the same in between. The question is left open; the theorem states only its condition. -/
namespace Talmud.AssessmentByTenOrThree
open Catalog

def paragraph17 : List String := ["בעי", "רבא", "אמדוהו", "אומד", "של", "נזקין", "ואמר", "דמי", "עלי", "מהו", "מי", "אמר", "הא", "אמדוהו", "חדא", "זימנא", "או", "דילמא", "שאני", "אומדנא", "דבי", "עשרה", "מאומדנא", "דבי", "תלתא"]
def paragraph18 : List String := ["אם", "תמצא", "לומר", "שאני", "אומדנא", "דבי", "עשרה", "מאומדנא", "דבי", "תלתא", "אמר", "דמי", "עלי", "ואמדוהו", "וחזר", "ואמר", "דמי", "עלי", "מהו", "הכא", "ודאי", "אמדוהו", "בי", "עשרה", "או", "דילמא", "שבח", "ביני", "וביני"]

def words : List String := paragraph17 ++ paragraph18
abbrev reuse (sameKindOfCourt unchangedSince : Bool) := sameKindOfCourt && unchangedSince

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (t n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 19).take 6 = ["אומדנא", "דבי", "עשרה", "מאומדנא", "דבי", "תלתא"]) ∧
    (t = 3 → n = 10 → n - t = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 51).take 3 = ["שבח", "ביני", "וביני"]) ∧
    (reuse true u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.AssessmentByTenOrThree
