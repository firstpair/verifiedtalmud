import VerifiedTalmud.Catalog
/-! 76a:9–10. A gap of less than four handbreadths; the Rabbis say less than three. He is taken to be the Tanna of Usha, Rabban Shimon ben Gamliel (ii). Four by four handbreadths. -/
namespace Talmud.GapLessThanFourAndTheWindow
open Catalog

def paragraph9 : List String := ["גמ׳", "לימא", "תנן", "סתמא", "כר\"ש", "בן", "גמליאל", "דאמר", "כל", "פחות", "מד'", "כלבוד", "דמי"]
def paragraph10 : List String := ["אפי'", "תימא", "כרבנן", "עד", "כאן", "לא", "פליגי", "רבנן", "עליה", "דרשב\"ג", "אלא", "לענין", "לבודין", "אבל", "לענין", "פתחא", "אפי'", "רבנן", "מודו", "דאי", "איכא", "ד'", "על", "ד'", "חשיב", "ואי", "לא", "לא", "חשיב:"]

def words : List String := paragraph9 ++ paragraph10
abbrev lavud (rsg : Bool) (gap : Nat) : Bool := if rsg then decide (gap < 4) else decide (gap < 3)
abbrev windowCounts (side : Nat) : Bool := decide (side ≥ 4)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 4).take 3 = ["כר\"ש", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 6 = ["דאמר", "כל", "פחות", "מד'", "כלבוד", "דמי"]) ∧
    (lavud true 3 = true ∧ lavud false 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 32).take 6 = ["דאי", "איכא", "ד'", "על", "ד'", "חשיב"]) ∧
    (windowCounts 4 = true ∧ windowCounts 3 = false ∧ lavud true 3 = !windowCounts 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GapLessThanFourAndTheWindow
