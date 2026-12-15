import VerifiedTalmud.Catalog
/-! 23b:5. The flag marks that the Rabbis disagree. The first question is whether they disagree with Rabbi Eliezer ben Yaakov at all; if they do, a second question opens. He is left unnamed because his two catalog entries cannot be told apart. Two: whether they disagree, and whether the halakha follows him. -/
namespace Talmud.DoTheRabbisDisputeTheGateAndPorch
open Catalog

def words : List String := ["איבעיא", "להו", "פליגי", "רבנן", "עליה", "דרבי", "אליעזר", "בן", "יעקב", "או", "לא", "ואם", "תימצי", "לומר", "פליגי", "הלכתא", "כוותיה", "או", "לא", "תא", "שמע", "דתנן", "האומר", "לחבירו"]

abbrev questions (dispute : Bool) : Nat := if dispute then 2 else 1

theorem textualCase (d : Bool) :
    ((words.drop 2).take 3 = ["פליגי", "רבנן", "עליה"]) ∧
    ((questions d == 2) = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 15).take 4 = ["הלכתא", "כוותיה", "או", "לא"]) ∧
    (questions true = 2 ∧ questions false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoTheRabbisDisputeTheGateAndPorch
