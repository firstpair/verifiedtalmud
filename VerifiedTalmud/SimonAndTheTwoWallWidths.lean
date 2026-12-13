import VerifiedTalmud.Catalog
/-! 7a:3–5. Use a common subdivision of a handbreadth and read each extra amount as strictly positive. Compare the two reported strip tests with the same gap, leaving the alternative attribution open. For the passageway layout under the wider strip proposal, the strip exceeds the gap by at least a handbreadth plus two subdivisions. Both strict inequalities contribute. -/
namespace Talmud.SimonAndTheTwoWallWidths
open Catalog

def paragraph3 : List String := ["רבי", "סימון", "ואיתימא", "רבי", "יהושע", "בן", "לוי", "אמר", "עושה", "לו", "טפח", "שוחק", "ומעמידו", "בפחות", "משלשה", "טפחים", "סמוך", "לדופן", "וכל", "פחות", "משלשה", "סמוך", "לדופן", "כלבוד", "דמי"]
def paragraph4 : List String := ["אמר", "רב", "יהודה", "סוכה", "העשויה", "כמבוי", "כשרה", "ואותו", "טפח", "מעמידו", "לכל", "רוח", "שירצה"]
def paragraph5 : List String := ["רבי", "סימון", "ואיתימא", "ר'", "יהושע", "בן", "לוי", "אמר", "עושה", "לו", "פס", "ארבעה", "ומשהו", "ומעמידו", "בפחות", "משלשה", "סמוך", "לדופן", "וכל", "פחות", "משלשה", "סמוך", "לדופן", "כלבוד", "דמי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev placement (units minimum width gap : Nat) := minimum < width ∧ gap < 3*units

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 3).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-simon» then decide ((words.drop 0).take 2 = ["רבי", "סימון"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 26).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (u w g : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 10).take 2 = ["טפח", "שוחק"] ∧
     (words.drop 48).take 3 = ["פס", "ארבעה", "ומשהו"] ∧
     (words.drop 52).take 4 = ["בפחות", "משלשה", "סמוך", "לדופן"]) ∧
    ((placement u u w g ∧ ¬ placement u (4*u) w g) ↔ u < w ∧ w ≤ 4*u ∧ g < 3*u) := by
  refine ⟨by decide, ?_⟩
  unfold placement
  omega

theorem consequence (u w g : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 18).take 7 = ["וכל", "פחות", "משלשה", "סמוך", "לדופן", "כלבוד", "דמי"] ∧
     (words.drop 28).take 3 = ["סוכה", "העשויה", "כמבוי"] ∧
     (words.drop 48).take 3 = ["פס", "ארבעה", "ומשהו"]) ∧
    (placement u (4*u) w g → g + u + 2 ≤ w) := by
  refine ⟨by decide, ?_⟩
  unfold placement
  omega

end Talmud.SimonAndTheTwoWallWidths
