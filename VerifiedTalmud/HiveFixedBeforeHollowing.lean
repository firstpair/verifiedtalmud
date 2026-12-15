import VerifiedTalmud.Catalog
/-! 66a:6–7. The first flag marks Rabbi Eliezer’s view, the second that it was hollowed before it was fixed. For him it is like the ground even then; for the Rabbis only when fixed first. The flag marks a flat wooden vessel, whose impurity is only rabbinic. Rabbi Eliezer is ben Hyrcanus. -/
namespace Talmud.HiveFixedBeforeHollowing
open Catalog

def paragraph6 : List String := ["מני", "אי", "רבי", "אליעזר", "אפילו", "חקקו", "ולבסוף", "קבעו", "אי", "רבנן", "אפילו", "קבעו", "ולבסוף", "חקקו", "נמי"]
def paragraph7 : List String := ["לעולם", "רבי", "אליעזר", "היא", "ושאני", "פשוטי", "כלי", "עץ", "דטומאה", "דרבנן"]

def words : List String := paragraph6 ++ paragraph7
abbrev likeGround (eliezer hollowedFirst : Bool) : Bool := eliezer || !hollowedFirst
abbrev impureByRabbis (flatWood : Bool) : Bool := flatWood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 4 = ["אפילו", "חקקו", "ולבסוף", "קבעו"]) ∧
    (likeGround true h = true ∧ likeGround false h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 6 = ["ושאני", "פשוטי", "כלי", "עץ", "דטומאה", "דרבנן"]) ∧
    (impureByRabbis f = f ∧ likeGround f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HiveFixedBeforeHollowing
