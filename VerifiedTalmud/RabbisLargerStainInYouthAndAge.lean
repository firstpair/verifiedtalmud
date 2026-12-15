import VerifiedTalmud.Catalog
/-! 14b:2–3. A stain larger than a split bean, to exclude blood of a crushed louse; such a stain surely came from her body. The first flag marks the ruling of Rabbi’s youth; the second a stain larger than a bean. In his youth Rabbi declared such a woman impure as a menstruant even without that measure. -/
namespace Talmud.RabbisLargerStainInYouthAndAge
open Catalog

def paragraph2 : List String := ["ורבי", "סבר", "בעינן", "כגריס", "ועוד", "לאפוקי", "מדם", "מאכולת", "וכיון", "דנפק", "לה", "מדם", "מאכולת", "ודאי", "מגופה", "אתא"]
def paragraph3 : List String := ["מאי", "לאו", "בזקנותו", "קאי", "הא", "בילדותו", "טימא", "משום", "נדה", "שמע", "מינה"]

def words : List String := paragraph2 ++ paragraph3
abbrev impureStain (rabbisYouth largerThanBean : Bool) := rabbisYouth || largerThanBean

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["ורבי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 5 = ["ורבי", "סבר", "בעינן", "כגריס", "ועוד"]) ∧
    (impureStain false g = g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 20).take 5 = ["הא", "בילדותו", "טימא", "משום", "נדה"]) ∧
    (impureStain true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RabbisLargerStainInYouthAndAge
