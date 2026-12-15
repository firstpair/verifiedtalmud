import VerifiedTalmud.Catalog
/-! 34b:10. The first flag marks a kind classed as a vegetable, the second that it grows in a vineyard. Reeds counted as trees are not diverse kinds; those counted as vegetables are, when sown in a vineyard. The first flag marks that the mishna speaks of hard reeds, the second that the baraita calls them trees. The baraita that counts reeds as trees speaks of hard reeds, so the two agree exactly when both flags agree. -/
namespace Talmud.HardReedsAndKilayim
open Catalog

def words : List String := ["א\"ל", "התם", "בעוזרדין", "ומנא", "תימרא", "דשני", "לן", "בין", "עוזרדין", "לשאין", "עוזרדין", "דתניא", "הקנין", "והאטדין", "וההגין", "מין", "אילן", "הן", "ואינן", "כלאים", "בכרם", "ותניא", "אידך", "הקנים", "והקידן", "והאורבנין", "מין", "ירק", "הן", "והן", "כלאים", "בכרם", "קשיא", "אהדדי"]

abbrev kilayim (vegetable inVineyard : Bool) : Bool := vegetable && inVineyard
abbrev reconciled (hardInMishna treeInBaraita : Bool) : Bool := hardInMishna == treeInBaraita

theorem textualCase (v : Bool) :
    ((words.drop 29).take 3 = ["והן", "כלאים", "בכרם"]) ∧
    (kilayim false v = false ∧ kilayim true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (t : Bool) :
    ((words.drop 1).take 2 = ["התם", "בעוזרדין"]) ∧
    (reconciled true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.HardReedsAndKilayim
