import VerifiedTalmud.Catalog
/-! 66a:19. Parched in fire. They singed it, per Rabbi Meir. -/
namespace Talmud.ParchedInFire
open Catalog

def words : List String := ["גמ׳", "תנו", "רבנן", "אביב", "זה", "אביב", "קלוי", "באש", "מלמד", "שהיו", "ישראל", "מהבהבין", "אותו", "באש", "כדי", "לקיים", "בו", "מצות", "קלי", "דברי", "ר'", "מאיר", "וחכמים", "אומרים"]

abbrev singed3718 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 20).take 2 = ["ר'", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 5 = ["אביב", "זה", "אביב", "קלוי", "באש"]) ∧
    (singed3718 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 6 = ["מלמד", "שהיו", "ישראל", "מהבהבין", "אותו", "באש"]) ∧
    (singed3718 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ParchedInFire
