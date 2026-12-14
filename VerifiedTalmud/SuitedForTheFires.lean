import VerifiedTalmud.Catalog
/-! 83a:15–16. The first flag marks an item suited to the altar, the second that it ascended; only such an item, once up, is sanctified and is not taken down. For Rabbi Yehoshua the test is fitness to be consumed by the fires (first flag); an item that has ascended (second flag) then stays, as the burnt offering of the verse. -/
namespace Talmud.SuitedForTheFires
open Catalog

def paragraph15 : List String := ["מתני'", "המזבח", "מקדש", "[את]", "הראוי", "לו"]
def paragraph16 : List String := ["רבי", "יהושע", "אומר", "כל", "הראוי", "לאישים", "אם", "עלה", "לא", "ירד", "שנאמר", "(ויקרא", "ו,", "ב)", "היא", "העולה", "על", "מוקדה", "מה", "עולה", "שהיא", "ראויה", "לאישים", "אם", "עלתה", "לא", "תרד", "אף", "כל", "שהוא", "ראוי", "לאישים", "אם", "עלה", "לא", "ירד"]

def words : List String := paragraph15 ++ paragraph16
abbrev altarSanctifies (suitedToAltar ascended : Bool) := suitedToAltar && ascended
abbrev staysOnAltar (fitForFires ascended : Bool) := fitForFires && ascended

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 6).take 3 = ["רבי", "יהושע", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 1).take 2 = ["המזבח", "מקדש"]) ∧
    (altarSanctifies true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 9).take 7 = ["כל", "הראוי", "לאישים", "אם", "עלה", "לא", "ירד"]) ∧
    (staysOnAltar f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SuitedForTheFires
