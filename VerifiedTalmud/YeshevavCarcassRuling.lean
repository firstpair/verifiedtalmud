import VerifiedTalmud.Catalog
/-! 32a:17. A value of true stands for the status of a carcass. The opposing view is given under an abbreviated name and is not encoded. The cases share one ruling in his name. -/
namespace Talmud.YeshevavCarcassRuling
open Catalog

def words : List String := ["מתני׳", "שחט", "את", "הוושט", "ופסק", "את", "הגרגרת", "או", "פסק", "את", "הגרגרת", "ואח\"כ", "שחט", "את", "הוושט", "או", "שחט", "אחד", "מהן", "והמתין", "לה", "עד", "שמתה", "או", "שהחליד", "את", "הסכין", "תחת", "השני", "ופסקו", "רבי", "ישבב", "אומר", "נבלה", "ר\"ע", "אומר", "טרפה"]

abbrev carcass (p : Person) : Option Bool := if p = «rabbi-yeshevav» then some true else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yeshevav» then decide ((words.drop 31).take 1 = ["ישבב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yeshevav» = true ∧
     (words.drop 30).take 4 = ["רבי", "ישבב", "אומר", "נבלה"]) ∧
    (carcass «rabbi-yeshevav» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yeshevav» = true ∧
     (words.drop 1).take 6 = ["שחט", "את", "הוושט", "ופסק", "את", "הגרגרת"]) ∧
    (carcass «rabbi-yeshevav» ≠ none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YeshevavCarcassRuling
