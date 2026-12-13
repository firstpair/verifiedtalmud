import VerifiedTalmud.Catalog
/-! 98a:15. Rabbi Yehoshua ben Levi’s report at the cave gives a surplus of one voice. This count alone does not identify the speaker. Even allowing some visible figures to be silent, matching at most one voice to each of them leaves at least one voice unmatched. -/
namespace Talmud.CaveVoicesAtTheEntrance
open Catalog

def words : List String := ["ר'", "יהושע", "בן", "לוי", "אשכח", "לאליהו", "דהוי", "קיימי", "אפיתחא", "דמערתא", "דרבי", "שמעון", "בן", "יוחאי", "אמר", "ליה", "אתינא", "לעלמא", "דאתי", "אמר", "ליה", "אם", "ירצה", "אדון", "הזה", "אמר", "רבי", "יהושע", "בן", "לוי", "שנים", "ראיתי", "וקול", "ג'", "שמעתי"]

def tally (seen heard : Nat) := seen = 2 ∧ heard = 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 26).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «elijah» then decide ((words.drop 5).take 1 = ["לאליהו"]) else
  false

theorem textualCase (s h : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 30).take 5 = ["שנים", "ראיתי", "וקול", "ג'", "שמעתי"]) ∧
    (tally s h → h = s + 1) := by
  refine ⟨by decide, ?_⟩
  unfold tally
  omega

theorem consequence (s h matched : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 30).take 5 = ["שנים", "ראיתי", "וקול", "ג'", "שמעתי"]) ∧
    (tally s h → matched ≤ s → 1 ≤ h - matched) := by
  refine ⟨by decide, ?_⟩
  unfold tally
  omega

end Talmud.CaveVoicesAtTheEntrance
