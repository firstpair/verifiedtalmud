import VerifiedTalmud.Catalog
/-! 18b:1. The extra words, not needed for the eighth day, are applied to the seventh. The flags are Rabbi’s view and that the nazirite has brought his offerings; on the Rabbis’ view the count waits for the offerings. They teach that he begins counting his naziriteship of purity on the eighth day even before bringing his offerings. -/
namespace Talmud.RabbiAndOnThatDay
open Catalog

def words : List String := ["ביום", "ההוא", "למה", "לי", "אם", "אינו", "ענין", "לשמיני", "תנהו", "ענין", "לשביעי", "ורבי", "נמי", "הכתיב", "ביום", "ההוא", "אמר", "לך", "רבי", "ההוא", "להכי", "הוא", "דאתא", "לומר", "לך", "אע\"פ", "שלא", "הביא", "קרבנותיו"]

abbrev countStarts (rabbiView broughtOfferings : Bool) : Bool := rabbiView || broughtOfferings

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 16).take 3 = ["אמר", "לך", "רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 4 = ["ביום", "ההוא", "למה", "לי"]) ∧
    (countStarts false true = true ∧ countStarts false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 16).take 7 = ["אמר", "לך", "רבי", "ההוא", "להכי", "הוא", "דאתא"]) ∧
    (countStarts true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RabbiAndOnThatDay
