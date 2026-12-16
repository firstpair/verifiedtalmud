import VerifiedTalmud.Catalog
/-! 49a:7. Rabbi Shimon contrasts taking the garment with taking the gold coin. The first field records acquisition. The second field tracks the warning in the specific case of reneging after the coin changed hands. -/
namespace Talmud.GarmentGoldAndReneging
open Catalog

def words : List String := ["מיתיבי", "ר'", "שמעון", "אומר", "אף", "על", "פי", "שאמרו", "טלית", "קונה", "דינר", "זהב", "ואין", "דינר", "זהב", "קונה", "טלית", "מכל", "מקום", "כך", "הלכה", "אבל", "אמרו", "מי", "שפרע", "מאנשי", "דור", "המבול", "ומאנשי", "דור", "הפלגה", "הוא", "עתיד", "ליפרע", "ממי", "שאינו", "עומד", "בדיבורו"]

abbrev trade510 (garment reneges : Bool) := (garment, !garment && reneges)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["ר'", "שמעון"]) else
  false

theorem textualCase (g r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 9 = ["טלית", "קונה", "דינר", "זהב", "ואין", "דינר", "זהב", "קונה", "טלית"]) ∧
    ((trade510 g r).1 = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 31).take 7 = ["הוא", "עתיד", "ליפרע", "ממי", "שאינו", "עומד", "בדיבורו"]) ∧
    (trade510 false true = (false, true)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GarmentGoldAndReneging
