import VerifiedTalmud.Catalog
/-! 77a:5–6. For domains by Torah law, Rav agrees with Rav Dimi. The first flag marks domains by Torah law, the second that the Sages reinforced their words. For rabbinic domains, reinforced more than Torah law, Rav’s stringency applies instead of Rav Dimi’s rule. -/
namespace Talmud.RabbisReinforcedTheirWords
open Catalog

def paragraph5 : List String := ["ורב", "לית", "ליה", "דרב", "דימי", "אי", "ברשויות", "דאורייתא", "הכי", "נמי"]
def paragraph6 : List String := ["הכא", "במאי", "עסקינן", "ברשויות", "דרבנן", "וחכמים", "עשו", "חיזוק", "לדבריהם", "יותר", "משל", "תורה"]

def words : List String := paragraph5 ++ paragraph6
abbrev followsDimi (torahDomains reinforced : Bool) : Bool := torahDomains || !reinforced

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["ורב"]) else
  if p = «rav-dimi» then decide ((words.drop 3).take 2 = ["דרב", "דימי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 5).take 5 = ["אי", "ברשויות", "דאורייתא", "הכי", "נמי"]) ∧
    (followsDimi true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 15).take 7 = ["וחכמים", "עשו", "חיזוק", "לדבריהם", "יותר", "משל", "תורה"]) ∧
    (followsDimi t r = false ↔ t = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

end Talmud.RabbisReinforcedTheirWords
