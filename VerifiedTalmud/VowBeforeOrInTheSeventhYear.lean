import VerifiedTalmud.Catalog
/-! 42a:2. Rav and Shmuel forbid both entering the field and eating the overhanging produce. Entry stays forbidden and the overhanging produce is permitted. -/
namespace Talmud.VowBeforeOrInTheSeventhYear
open Catalog

def words : List String := ["גמ׳", "רב", "ושמואל", "דאמרי", "תרוייהו", "נכסים", "אלו", "עליך", "לפני", "שביעית", "אין", "יורד", "לתוך", "שדהו", "ואינו", "אוכל", "מן", "הנוטות", "אע\"פ", "שהגיע", "שביעית", "ואם", "בשביעית", "נדר", "אין", "יורד", "לתוך", "שדהו", "אבל", "אוכל", "מן", "הנוטות"]

abbrev eatsOverhang (vowedInSeventhYear : Bool) := vowedInSeventhYear
abbrev entersField (vowedInSeventhYear : Bool) := vowedInSeventhYear && false

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["רב", "ושמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["ושמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 10 = ["לפני", "שביעית", "אין", "יורד", "לתוך", "שדהו", "ואינו", "אוכל", "מן", "הנוטות"]) ∧
    (eatsOverhang false = false ∧ entersField false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 21).take 11 = ["ואם", "בשביעית", "נדר", "אין", "יורד", "לתוך", "שדהו", "אבל", "אוכל", "מן", "הנוטות"]) ∧
    (eatsOverhang true = true ∧ entersField true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VowBeforeOrInTheSeventhYear
