import VerifiedTalmud.Catalog
/-! 8b:3–5. The first flag marks that the place of slaughter is hot, the second that the knife’s pressure makes it absorb. Rav says peel; Rabba bar bar Hana says rinse. If the area is hot, peeling is needed. The flags are as before. In the second version all agree the area is cold, and for Rav it absorbs through the knife’s pressure. -/
namespace Talmud.PeelingOrRinsingAfterAGentilesKnife
open Catalog

def paragraph3 : List String := ["אתמר", "השוחט", "בסכין", "של", "עובדי", "כוכבים", "רב", "אמר", "קולף", "ורבה", "בר", "בר", "חנה", "אמר", "מדיח", "לימא", "בהא", "קמיפלגי", "דמר", "סבר", "בית", "השחיטה", "צונן", "ומר", "סבר", "בית", "השחיטה", "רותח"]
def paragraph4 : List String := ["לא", "דכ\"ע", "בית", "השחיטה", "רותח", "הוא", "מאן", "דאמר", "קולף", "שפיר", "ומאן", "דאמר", "מדיח", "איידי", "דטרידי", "סימנין", "לאפוקי", "דם", "לא", "בלעי"]
def paragraph5 : List String := ["איכא", "דאמרי", "דכ\"ע", "בית", "השחיטה", "צונן", "מאן", "דאמר", "מדיח", "שפיר", "מאן", "דאמר", "קולף", "אגב", "דוחקא", "דסכינא", "בלע"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev mustPeel (hotArea knifePressure : Bool) : Bool := hotArea || knifePressure

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 3 = ["רב", "אמר", "קולף"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 9).take 4 = ["ורבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 6).take 9 = ["רב", "אמר", "קולף", "ורבה", "בר", "בר", "חנה", "אמר", "מדיח"]) ∧
    (mustPeel true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 61).take 4 = ["אגב", "דוחקא", "דסכינא", "בלע"]) ∧
    (mustPeel false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PeelingOrRinsingAfterAGentilesKnife
