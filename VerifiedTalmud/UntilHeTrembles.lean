import VerifiedTalmud.Catalog
/-! 24b:2. The first flag marks a priest without blemish, the second that his hands and feet tremble. He serves until he ages, defined as trembling. The flag marks the report. Rabbi Ela reports it from Rabbi Ḥanina, taken as Rabbi Ḥanina bar Ḥama. Rabbi Ela (רבי אלעא) may be Rabbi Il’a (rabbi-ilaa, spelled אילעא) but the spelling differs, so he is not linked. -/
namespace Talmud.UntilHeTrembles
open Catalog

def words : List String := ["עד", "שיזקין", "עד", "כמה", "אמר", "רבי", "אלעא", "אמר", "ר'", "חנינא", "עד", "שירתת"]

abbrev eligiblePriest (unblemished trembles : Bool) := unblemished && !trembles
def sourceOf (reported : Bool) : Option Person := if reported then some «rabbi-chanina-b-chama» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 8).take 2 = ["ר'", "חנינא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 10).take 2 = ["עד", "שירתת"]) ∧
    (eligiblePriest true false = true ∧ eligiblePriest true true = false ∧ eligiblePriest false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 4 = ["עד", "שיזקין", "עד", "כמה"]) ∧
    (sourceOf true = some «rabbi-chanina-b-chama» ∧ sourceOf false = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilHeTrembles
