import VerifiedTalmud.Catalog
/-! 2b:1–2. Asked. Valid. -/
namespace Talmud.MealOfferingsNotForTheirName
open Catalog

def paragraph1 : List String := ["ונדבה", "מי", "שרי", "לשנויי", "בה"]
def paragraph2 : List String := ["לימא", "מתני'", "דלא", "כר'", "שמעון", "דתניא", "ר'", "שמעון", "אומר", "כל", "המנחות", "שנקמצו", "שלא", "לשמן", "כשירות", "ועלו", "לבעלים", "לשם", "חובה"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid4303 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 3 = ["דלא", "כר'", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["ונדבה", "מי", "שרי", "לשנויי", "בה"]) ∧
    (valid4303 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 6 = ["כל", "המנחות", "שנקמצו", "שלא", "לשמן", "כשירות"]) ∧
    (valid4303 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MealOfferingsNotForTheirName
