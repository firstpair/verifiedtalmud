import VerifiedTalmud.Catalog
/-! 106b:2. After two losses (a presumption by two) he need not plant a third time; the Gemara assigns this to Rabbi (Yehuda HaNasi). A presumption needs three: he plants a third time but not a fourth. The Gemara assigns this to Rabban Shimon ben Gamliel, Rabbi’s father (the catalog’s (II)). -/
namespace Talmud.ThirdPlantingRabbiAndRabbanShimon
open Catalog

def words : List String := ["תני", "חדא", "פעם", "ראשונה", "ושניה", "זורעה", "ושלישית", "אינו", "זורעה", "ותניא", "אידך", "שלישית", "זורעה", "רביעית", "אינו", "זורעה", "לא", "קשיא", "הא", "כרבי", "הא", "כרשב\"ג"]

abbrev replants (attempt : Nat) (followsRsg : Bool) : Bool := if followsRsg then decide (attempt < 4) else decide (attempt < 3)
abbrev firstAuthority : Person := «rabi»
abbrev secondAuthority : Person := «rabban-shimon-b-gamliel-(ii)»

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 19).take 1 = ["כרבי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 21).take 1 = ["כרשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 2).take 7 = ["פעם", "ראשונה", "ושניה", "זורעה", "ושלישית", "אינו", "זורעה"]) ∧
    (firstAuthority = «rabi» ∧ replants 2 false = true ∧ replants 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 11).take 5 = ["שלישית", "זורעה", "רביעית", "אינו", "זורעה"]) ∧
    (secondAuthority = «rabban-shimon-b-gamliel-(ii)» ∧ replants 3 true = true ∧ replants 4 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirdPlantingRabbiAndRabbanShimon
