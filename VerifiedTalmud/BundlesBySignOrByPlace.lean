import VerifiedTalmud.Catalog
/-! 22b:15–16. The first flag marks large sheaves, the second a secluded area. Sheaves anywhere, and bundles in a secluded area, are proclaimed; Rabba explains by the sign and Rava by the place. The first flag marks a public area, the second small bundles. Both together let the finder keep them, since a mark that will be trampled is no mark. -/
namespace Talmud.BundlesBySignOrByPlace
open Catalog

def paragraph15 : List String := ["ת\"ש", "כריכות", "ברה\"ר", "הרי", "אלו", "שלו", "ברה\"י", "נוטל", "ומכריז", "והאלומות", "בין", "ברה\"ר", "ובין", "ברה\"י", "נוטל", "ומכריז", "רבה", "היכי", "מתרץ", "לה", "ורבא", "היכי", "מתרץ", "לה", "רבה", "מתרץ", "לטעמיה", "בסימן", "ורבא", "מתרץ", "לטעמיה", "במקום"]
def paragraph16 : List String := ["רבה", "מתרץ", "לטעמיה", "בסימן", "כריכות", "ברשות", "הרבים", "הרי", "אלו", "שלו", "משום"]

def words : List String := paragraph15 ++ paragraph16
abbrev proclaims (sheaves secluded : Bool) : Bool := sheaves || secluded
abbrev finderKeeps (publicArea smallBundle : Bool) : Bool := publicArea && smallBundle

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 16).take 1 = ["רבה"]) else
  if p = «rava» then decide ((words.drop 20).take 1 = ["ורבא"]) else
  false

theorem textualCase (s x : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 7 = ["והאלומות", "בין", "ברה\"ר", "ובין", "ברה\"י", "נוטל", "ומכריז"]) ∧
    (proclaims s x = true ↔ s = true ∨ x = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases x <;> decide

theorem consequence (p b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 6 = ["כריכות", "ברשות", "הרבים", "הרי", "אלו", "שלו"]) ∧
    (finderKeeps p b = true ↔ p = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

end Talmud.BundlesBySignOrByPlace
