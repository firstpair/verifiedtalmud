import VerifiedTalmud.Catalog
/-! 75a:13. He smears them again and again until the whole log is used, so nothing is left, whatever was used in the first smearing. He smears only the chi shape and the rest of the log is eaten by the priests: the remainder is the log less what was used. Rabbi Shimon, whom Rabbi Shimon ben Yehuda cites, is Rabbi Shimon bar Yoḥai. -/
namespace Talmud.WafersSmearedUntilTheLogEnds
open Catalog

def words : List String := ["תניא", "אידך", "רקיקין", "הבאים", "בפני", "עצמן", "מביא", "לוג", "שמן", "ומושחן", "וחוזר", "ומושחן", "עד", "שיכלה", "כל", "שמן", "שבלוג", "רבי", "שמעון", "בן", "יהודה", "אומר", "משום", "רבי", "שמעון", "מושחן", "כמין", "כי", "ושאר", "השמן", "נאכל", "לכהנים:"]

abbrev oilLeftForPriests (followsShimon : Bool) (log used : Nat) : Nat := if followsShimon then log - used else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 17).take 4 = ["רבי", "שמעון", "בן", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 3 = ["משום", "רבי", "שמעון"]) else
  false

theorem textualCase (l u : Nat) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 5 = ["עד", "שיכלה", "כל", "שמן", "שבלוג"]) ∧
    (oilLeftForPriests false l u = 0) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (l u : Nat) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 4 = ["ושאר", "השמן", "נאכל", "לכהנים:"]) ∧
    (oilLeftForPriests true l u = l - u) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.WafersSmearedUntilTheLogEnds
