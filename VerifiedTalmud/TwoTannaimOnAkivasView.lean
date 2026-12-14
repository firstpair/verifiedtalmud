import VerifiedTalmud.Catalog
/-! 20a:1–2. The first flag selects the first baraita, the second whether erasing the scroll (rather than removing the handful of the meal offering) is the indispensable act. One baraita makes erasure indispensable, the other the handful. Two tannaim report Rabbi Akiva differently, so no single version makes both acts indispensable. -/
namespace Talmud.TwoTannaimOnAkivasView
open Catalog

def paragraph1 : List String := ["קשיא", "דר'", "עקיבא", "אדרבי", "עקיבא", "התם", "אמר", "מחיקה", "מעכבא", "והכא", "אמר", "קומץ", "מעכב"]
def paragraph2 : List String := ["תרי", "תנאי", "ואליבא", "דר\"ע"]

def words : List String := paragraph1 ++ paragraph2
abbrev indispensable (firstVersion erasure : Bool) : Bool := firstVersion == erasure

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 2 = ["אדרבי", "עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 8 = ["התם", "אמר", "מחיקה", "מעכבא", "והכא", "אמר", "קומץ", "מעכב"]) ∧
    (indispensable true true = true ∧ indispensable false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 2 = ["תרי", "תנאי"]) ∧
    (indispensable v true ≠ indispensable v false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TwoTannaimOnAkivasView
