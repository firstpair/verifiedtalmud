import VerifiedTalmud.Catalog
/-! 10b:5. The sin offering is the source case. The model isolates the defect of offering under a different designation. Eliezer transfers the same test to the guilt offering. Other defects lie outside this comparison. -/
namespace Talmud.EliezersAnalogyOfOfferings
open Catalog

def words : List String := ["אמר", "לו", "ר'", "אליעזר", "הרי", "אומר", "(ויקרא", "ו,", "י)", "כחטאת", "כאשם", "מה", "חטאת", "שלא", "לשמו", "פסול", "אף", "אשם", "שלא", "לשמו", "פסול"]

abbrev unfitByIntent (sin guilt wrong : Bool) := (sin || guilt) && wrong

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 2 = ["כחטאת", "כאשם"] ∧
     (words.drop 11).take 5 = ["מה", "חטאת", "שלא", "לשמו", "פסול"]) ∧
    (unfitByIntent true false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 5 = ["אף", "אשם", "שלא", "לשמו", "פסול"]) ∧
    (unfitByIntent false true w = unfitByIntent true false w ∧ unfitByIntent false true true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.EliezersAnalogyOfOfferings
