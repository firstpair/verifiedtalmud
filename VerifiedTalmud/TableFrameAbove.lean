import VerifiedTalmud.Catalog
/-! 96b:1–2. Exists. Below. -/
namespace Talmud.TableFrameAbove
open Catalog

def paragraph1 : List String := ["והאיכא", "מסגרתו"]
def paragraph2 : List String := ["כמאן", "דאמר", "מסגרתו", "למטה", "היתה", "ולמאן", "דאמר", "מסגרתו", "למעלה", "היתה", "פרקודי", "הוה", "מפרקדא", "ולחם", "בגויה", "דשלחן", "הוה", "יתיב"]

def words : List String := paragraph1 ++ paragraph2
abbrev frameBelow5514 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["והאיכא", "מסגרתו"]) ∧
    (frameBelow5514 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["כמאן", "דאמר", "מסגרתו", "למטה", "היתה"]) ∧
    (frameBelow5514 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TableFrameAbove
