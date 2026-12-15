import VerifiedTalmud.Catalog
/-! 1:10:3. The first flag marks a deactivated High Priest, the second that he offered his own tenth of an ephah. Status 0 means nothing was offered, 1 valid after the fact, 2 the proper case. Only the acting High Priest offers it properly; Rebbi Joḥanan speaks of a deactivated one who transgressed and offered it. The flags are as before. He rules that it is valid: once offered, the deactivated priest’s tenth of an ephah does not have status 0, whichever priest offered it. -/
namespace Talmud.DeactivatedPriestsTenthOfAnEphah
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן", "עָבַר", "וְהֵבִיא", "עֲשִׂירִית", "הָאֵיפָה", "שֶׁלּוֹ", "כָשֵׁר."]

abbrev status (deactivated offered : Bool) : Nat := if !offered then 0 else if deactivated then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 5 = ["עָבַר", "וְהֵבִיא", "עֲשִׂירִית", "הָאֵיפָה", "שֶׁלּוֹ"]) ∧
    (status true true = 1 ∧ status d false = 0) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 1 = ["כָשֵׁר."]) ∧
    (status d true ≠ 0) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DeactivatedPriestsTenthOfAnEphah
