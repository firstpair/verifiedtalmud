import VerifiedTalmud.Catalog
/-! 51b:16–17. The flags say whether the candle belongs to gentiles, honors the dead, or serves idolatry. The last flag says whether he benefits from its light. -/
namespace Talmud.CandlesNotBlessed
open Catalog

def paragraph16 : List String := ["בית", "שמאי", "אומרים", "שברא", "מאור", "האש", "וב\"ה", "אומרים", "בורא", "מאורי", "האש"]
def paragraph17 : List String := ["אין", "מברכין", "לא", "על", "הנר", "ולא", "על", "הבשמים", "של", "עכו\"ם", "ולא", "על", "הנר", "ולא", "על", "הבשמים", "של", "מתים", "ולא", "על", "הנר", "ולא", "על", "הבשמים", "של", "ע\"ז", "ואין", "מברכין", "על", "הנר", "עד", "שיאותו", "לאורו"]

def words : List String := paragraph16 ++ paragraph17
abbrev bless2247 (gentile dead idol benefit : Bool) := !(gentile || dead || idol) && benefit

theorem textualCase (g d i : Bool) :
    ((words.drop 11).take 18 = ["אין", "מברכין", "לא", "על", "הנר", "ולא", "על", "הבשמים", "של", "עכו\"ם", "ולא", "על", "הנר", "ולא", "על", "הבשמים", "של", "מתים"]) ∧
    (bless2247 g d i true = true ↔ g = false ∧ d = false ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases d <;> cases i <;> decide

theorem consequence  :
    ((words.drop 37).take 7 = ["ואין", "מברכין", "על", "הנר", "עד", "שיאותו", "לאורו"]) ∧
    (bless2247 false false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CandlesNotBlessed
