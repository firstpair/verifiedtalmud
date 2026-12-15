import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30b:7. The flags mark smelling it in Jericho and in the cities of Mikhvar. The mishna says it was smelled from Jericho. His father’s goats in the cities of Mikhvar sneezed from the fragrance, so it reached there too. -/
namespace Talmud.IncenseScentFromJerichoToMikhvar
open Catalog

def words : List String := ["מיריחו", "היו", "מריחין", "ריח", "פיטום", "הקטורת", "א\"ר", "אלעזר", "בן", "דגלאי", "עזים", "היו", "לאבא", "בערי", "המכוור", "והיו", "מתעטשות", "מריח", "פיטום", "הקטורת"]

abbrev reachesFragrance (fromJericho fromMikhvar : Bool) : Bool := fromJericho || fromMikhvar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-diglai» then decide ((words.drop 7).take 3 = ["אלעזר", "בן", "דגלאי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-elazar-b-diglai» = true ∧
     (words.drop 0).take 6 = ["מיריחו", "היו", "מריחין", "ריח", "פיטום", "הקטורת"]) ∧
    (reachesFragrance true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-elazar-b-diglai» = true ∧
     (words.drop 10).take 7 = ["עזים", "היו", "לאבא", "בערי", "המכוור", "והיו", "מתעטשות"]) ∧
    (reachesFragrance false true = true ∧ reachesFragrance false false = false ∧ reachesFragrance j true = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.IncenseScentFromJerichoToMikhvar
