import VerifiedTalmud.Catalog
/-! 36b:9. Measure only avoided tuition. Under the proposed local custom midrash normally costs zero. The question about local practice matters because gratuitous teaching saves the same amount at equal normal fees. -/
namespace Talmud.ShmuelOnTheLocalTuitionSaving
open Catalog

def words : List String := ["מלמדו", "מדרש", "הלכות", "ואגדות", "אבל", "לא", "ילמדנו", "מקרא:", "מקרא", "מאי", "טעמא", "לא", "ילמדנו", "משום", "דקמהני", "ליה", "מדרש", "נמי", "קמהני", "ליה", "אמר", "שמואל", "במקום", "שנוטלין", "שכר", "על", "המקרא", "ואין", "נוטלין", "שכר", "על", "המדרש", "מאי", "פסקא"]

abbrev saved (usual charged : Nat) := usual - charged

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 21).take 1 = ["שמואל"]) else
  false

theorem textualCase (bible : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 12 = ["אמר", "שמואל", "במקום", "שנוטלין", "שכר", "על", "המקרא", "ואין", "נוטלין", "שכר", "על", "המדרש"]) ∧
    (saved bible 0 > saved 0 0 ↔ 0 < bible) := by
  refine ⟨by decide, ?_⟩
  unfold saved
  omega

theorem consequence (a b : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 4 = ["מדרש", "נמי", "קמהני", "ליה"] ∧
     (words.drop 32).take 2 = ["מאי", "פסקא"]) ∧
    (saved a 0 = saved b 0 ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  unfold saved
  omega

end Talmud.ShmuelOnTheLocalTuitionSaving
