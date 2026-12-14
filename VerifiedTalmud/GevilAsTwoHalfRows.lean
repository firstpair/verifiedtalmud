import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3a:16–18. Measures are in half-handbreadths. A gazit wall is five handbreadths (10); half of it is 5, and the extra handbreadth (2) between the rows brings two rows to 12, i.e., six handbreadths. The flags mark knowledge by tradition and knowledge from a verse. The meaning of kefisin has no verse either; like it, the meaning of gevil as unplaned stones is a tradition. -/
namespace Talmud.GevilAsTwoHalfRows
open Catalog

def paragraph16 : List String := ["אמר", "ליה", "רבה", "בריה", "דרבא", "לרב", "אשי", "ממאי", "דגויל", "אבני", "דלא", "משפיא", "נינהו", "והאי", "טפח", "יתירא", "למורשא", "דקרנתא", "דילמא", "פלגא", "דגזית", "הוא", "והאי", "טפח", "יתירא", "לביני", "אורבי", "הוא"]
def paragraph17 : List String := ["כדקאמרינן", "כפיסין", "ארחי", "לבינין", "ליבני", "והאי", "טפח", "יתירא", "לביני", "אורבי"]
def paragraph18 : List String := ["אמר", "ליה", "וליטעמיך", "כפיסין", "ארחי", "מנלן", "אלא", "גמרא", "גמירי", "לה", "גויל", "נמי", "אבני", "דלא", "משפיא", "גמרא", "גמירי", "לה"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev twoRows (halfGazit gap : Nat) : Nat := 2 * halfGazit + gap
abbrev knownFrom (tradition verse : Bool) : Bool := tradition || verse

def inPassage (p : Person) : Bool :=
  if p = «rabba-son-of-rava» then decide ((words.drop 2).take 4 = ["רבה", "בריה", "דרבא", "לרב"]) else
  if p = «rav-ashi» then decide ((words.drop 5).take 3 = ["לרב", "אשי", "ממאי"]) else
  false

theorem textualCase (h g : Nat) :
    (inPassage «rabba-son-of-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 8 = ["פלגא", "דגזית", "הוא", "והאי", "טפח", "יתירא", "לביני", "אורבי"]) ∧
    (h = 5 → g = 2 → twoRows h g = 12) := by
  refine ⟨by decide, ?_⟩
  unfold twoRows
  omega

theorem consequence (t v : Bool) :
    (inPassage «rabba-son-of-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 44).take 6 = ["אלא", "גמרא", "גמירי", "לה", "גויל", "נמי"]) ∧
    (knownFrom true v = true ∧ (knownFrom t false = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases v <;> decide

end Talmud.GevilAsTwoHalfRows
