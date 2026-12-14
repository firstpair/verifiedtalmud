import VerifiedTalmud.Catalog
/-! 3b:4–5. The first flag marks the intermediate days, the second that the deceased is a Torah scholar. Before a scholar there is no Festival. Rabba bar Huna is taken to be the catalog’s Rabba bar Rav Huna. Weights order the three: the honor of the Torah shown to an individual is weighty, the Temple service next, and the Torah study of an individual light. -/
namespace Talmud.NoFestivalBeforeAScholar
open Catalog

def paragraph4 : List String := ["ואמר", "רבה", "בר", "הונא", "אין", "מועד", "בפני", "תלמיד", "חכם", "כל", "שכן", "חנוכה", "ופורים"]
def paragraph5 : List String := ["כבוד", "תורה", "קאמרת", "כבוד", "תורה", "דיחיד", "חמור", "תלמוד", "תורה", "דיחיד", "קל"]

def words : List String := paragraph4 ++ paragraph5
abbrev lamentAllowed (festival scholar : Bool) : Bool := !festival || scholar
abbrev weight (honorOfTorah templeService : Bool) : Nat := if honorOfTorah then 3 else if templeService then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 0).take 4 = ["ואמר", "רבה", "בר", "הונא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 4).take 5 = ["אין", "מועד", "בפני", "תלמיד", "חכם"]) ∧
    (lamentAllowed true s = s ∧ lamentAllowed false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 20).take 4 = ["תלמוד", "תורה", "דיחיד", "קל"]) ∧
    (weight false false < weight false true ∧ weight false true < weight true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFestivalBeforeAScholar
