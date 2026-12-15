import VerifiedTalmud.Catalog
/-! 63a:2. The flags mark cinnamon wood and its burning. The logs were cinnamon, and when burned their fragrance spread through the Land of Israel. Raḥava cites רבי יהודה, left unnamed since the text does not settle which Yehuda. Amounts are in barley-grain units. After Jerusalem was destroyed they were hidden away, and no more than a barley-grain’s worth remained. -/
namespace Talmud.CinnamonLogsOfJerusalem
open Catalog

def words : List String := ["אמר", "רחבה", "אמר", "רבי", "יהודה", "עצי", "ירושלים", "של", "קינמון", "היו", "ובשעה", "שהיו", "מסיקין", "מהן", "ריחן", "נודף", "בכל", "ארץ", "ישראל", "ומשחרבה", "ירושלים", "נגנזו", "ולא", "נשתייר", "אלא", "כשעורה", "ומשתכח", "בגזאי", "דצימצמאי", "מלכתא:"]

abbrev fragrant (cinnamon burning : Bool) : Bool := cinnamon && burning
abbrev available (destroyed : Bool) (amount : Nat) : Bool := !destroyed || amount ≤ 1

def inPassage (p : Person) : Bool :=
  if p = «rahava» then decide ((words.drop 0).take 2 = ["אמר", "רחבה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rahava» = true ∧
     (words.drop 5).take 5 = ["עצי", "ירושלים", "של", "קינמון", "היו"]) ∧
    (fragrant true true = true ∧ fragrant c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rahava» = true ∧
     (words.drop 19).take 3 = ["ומשחרבה", "ירושלים", "נגנזו"]) ∧
    (available true 1 = true ∧ available true 2 = false ∧ available false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CinnamonLogsOfJerusalem
