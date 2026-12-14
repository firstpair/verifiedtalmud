import VerifiedTalmud.Catalog
/-! 112a:14–15. The first flag records that he holds the house as his father’s heir, the second that witnesses against him are heard. Witnesses are accepted only in the presence of an adult opponent; a minor does not count as one. The first flag marks an adult opponent, the second his presence. -/
namespace Talmud.MinorShutTheDoors
open Catalog

def paragraph14 : List String := ["בר", "חמוה", "דרבי", "ירמיה", "טרק", "גלי", "באפיה", "דרבי", "ירמיה", "אתא", "לקמיה", "דרבי", "אבין"]
def paragraph15 : List String := ["אמר", "שלו", "הוא", "תובע", "א\"ל", "והא", "מייתינא", "סהדי", "דאחזקי", "ביה", "בחיי", "דאבוה", "א\"ל", "וכי", "מקבלין", "עדים"]

def words : List String := paragraph14 ++ paragraph15
abbrev accepted (opponentAdult opponentPresent : Bool) := opponentAdult && opponentPresent
abbrev heirKeeps (heir witnessesHeard : Bool) := heir && !witnessesHeard

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 2).take 3 = ["דרבי", "ירמיה", "טרק"]) else
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 10).take 3 = ["לקמיה", "דרבי", "אבין"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 4).take 3 = ["טרק", "גלי", "באפיה"]) ∧
    (heirKeeps true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 26).take 3 = ["וכי", "מקבלין", "עדים"]) ∧
    (accepted false p = false ∧ heirKeeps true (accepted false p) = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MinorShutTheDoors
