import VerifiedTalmud.Catalog
import VerifiedTalmud.DisagreementAboutDisagreement
/-! 81b:21. The single word introduces the resolution in 82a:1. The aligned answer assigns disagreement between Rabbi Yehuda and his colleagues to Shmuel’s reading, and agreement to Rabbi Yehoshua ben Levi’s. Compare the named interpreters rather than deciding the underlying dispute. Each reports a single view of the earlier disagreement. -/
namespace Talmud.RatherTwoReadersOfTheSameDisagreement
open Catalog

def words : List String := ["אלא"]

abbrev report1651 := Talmud.DisagreementAboutDisagreement.reports
abbrev who1651 (r : Talmud.DisagreementAboutDisagreement.Reader) := match r with | .first => «shmuel-(amora)» | .second => «rabbi-yehoshua-b-levi»
def inPassage (p : Person) : Bool := [«shmuel-(amora)»,«rabbi-yehoshua-b-levi»,«rabbi-yehudah-b-ilai»].contains p

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 1 = ["אלא"]) ∧
    (Talmud.DisagreementAboutDisagreement.words.take 4 = ["גברא","אגברא","קא","רמית"] ∧ report1651 .first true ∧ report1651 .second false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Talmud.DisagreementAboutDisagreement.Reader) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 1 = ["אלא"]) ∧
    (report1651 a true → report1651 b false → who1651 a ≠ who1651 b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RatherTwoReadersOfTheSameDisagreement
