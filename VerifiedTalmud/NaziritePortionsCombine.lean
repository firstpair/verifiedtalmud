import VerifiedTalmud.Catalog
/-! 4a:8–9. Amounts are in tenths of an olive-bulk. The Rabbis: the nazirite’s prohibitions combine, so two half olive-bulks of different grape products make up the olive-bulk for lashes. Rabbi Shimon: any amount incurs lashes; the olive-bulk was said only for an offering. ר״ש of the baraita is taken to be Rabbi Shimon bar Yoḥai. -/
namespace Talmud.NaziritePortionsCombine
open Catalog

def paragraph8 : List String := ["ולרבנן", "נמי", "הכתיב", "(במדבר", "ו,", "ד)", "מכל", "אשר", "יעשה", "מגפן", "היין", "אמרי", "לך", "רבנן", "התם", "לימד", "על", "איסורי", "נזיר", "שמצטרפים", "זה", "עם", "זה"]
def paragraph9 : List String := ["ור\"ש", "לית", "ליה", "צירוף", "דתניא", "ר\"ש", "אומר", "כל", "שהו", "למכות", "לא", "אמרו", "כזית", "אלא", "לענין", "קרבן:"]

def words : List String := paragraph8 ++ paragraph9
abbrev lashed (simeonView : Bool) (tenthsOfOlive : Nat) : Bool := if simeonView then decide (0 < tenthsOfOlive) else decide (10 ≤ tenthsOfOlive)
abbrev combined (a b : Nat) : Nat := a + b

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 23).take 1 = ["ור\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 8 = ["לימד", "על", "איסורי", "נזיר", "שמצטרפים", "זה", "עם", "זה"]) ∧
    (lashed false (combined 5 5) = true ∧ lashed false 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 8 = ["כל", "שהו", "למכות", "לא", "אמרו", "כזית", "אלא", "לענין"]) ∧
    (lashed true 1 = true ∧ lashed false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziritePortionsCombine
