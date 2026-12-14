import VerifiedTalmud.Catalog
/-! 72b:1–2. The flags mark the vestments’ atonement and a decree against Israel. Under a decree, only the vestments leave a remnant. The flags mark weaving the garment whole on the loom and a small remnant left for needlework. The school of Rabbi Shimon is abbreviated in the Hebrew and not linked. -/
namespace Talmud.GarmentsWovenWhole
open Catalog

def paragraph1 : List String := ["אלמלא", "בגדי", "כהונה", "לא", "נשתייר", "משונאיהן", "של", "ישראל", "שריד", "ופליט"]
def paragraph2 : List String := ["רבי", "שמואל", "בר", "נחמני", "אמר", "דבי", "ר\"ש", "תנא", "בגדים", "שגורדין", "אותן", "כברייתן", "מכליהן", "ומשרדין", "מהן", "כלום", "מאי", "היא", "ריש", "לקיש", "אמר", "אלו", "מעשה", "מחט"]

def words : List String := paragraph1 ++ paragraph2
abbrev remnantSurvives (vestments decreeAgainst : Bool) : Bool := vestments || !decreeAgainst
abbrev seradGarment (wovenWhole needleworkRemnant : Bool) : Bool := wovenWhole && needleworkRemnant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 10).take 5 = ["רבי", "שמואל", "בר", "נחמני", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 28).take 4 = ["ריש", "לקיש", "אמר", "אלו"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 5 = ["אלמלא", "בגדי", "כהונה", "לא", "נשתייר"]) ∧
    (remnantSurvives v true = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (w n : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 4 = ["בגדים", "שגורדין", "אותן", "כברייתן"] ∧
     (words.drop 31).take 3 = ["אלו", "מעשה", "מחט"]) ∧
    (seradGarment w n = true ↔ w = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases n <;> decide

end Talmud.GarmentsWovenWhole
