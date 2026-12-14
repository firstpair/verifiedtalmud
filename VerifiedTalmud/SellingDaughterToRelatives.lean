import VerifiedTalmud.Catalog
/-! 20a:3–5. He agrees with the Rabbis. The flags mark following Rabbi Eliezer and a sale where designation as a wife remains possible. The Rabbis concede where designation is possible: the buyer’s son may be designated for her. Rabbi Eliezer, who permits relatives, is taken as Rabbi Eliezer ben Hyrcanus. -/
namespace Talmud.SellingDaughterToRelatives
open Catalog

def paragraph3 : List String := ["ור\"מ", "לפסולין", "נפקא", "ליה", "מהיכא", "דנפקא", "ליה", "לר\"א", "בקרובים", "סבר", "לה", "כרבנן", "דאמרי", "אין", "מוכרה", "לקרובים"]
def paragraph4 : List String := ["תני", "חדא", "מוכרה", "לאביו", "ואין", "מוכרה", "לבנו", "ותניא", "אידך", "אין", "מוכרה", "לא", "לאביו", "ולא", "לבנו", "בשלמא", "אינו", "מוכרה", "לא", "לאביו", "ולא", "לבנו", "כרבנן", "אלא", "מוכרה", "לאביו", "ואין", "מוכרה", "לבנו", "כמאן"]
def paragraph5 : List String := ["לא", "כרבנן", "ולא", "כרבי", "אליעזר", "לעולם", "כרבנן", "מודו", "רבנן", "היכא", "דאיכא", "צד", "יעוד:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev maySellToRelative (followsEliezer designationPossible : Bool) := followsEliezer || designationPossible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 2 = ["ור\"מ", "לפסולין"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 49).take 3 = ["כרבי", "אליעזר", "לעולם"]) else
  false

theorem textualCase (e d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 7 = ["סבר", "לה", "כרבנן", "דאמרי", "אין", "מוכרה", "לקרובים"]) ∧
    (maySellToRelative e d = false ↔ e = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 51).take 7 = ["לעולם", "כרבנן", "מודו", "רבנן", "היכא", "דאיכא", "צד"]) ∧
    (maySellToRelative false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SellingDaughterToRelatives
