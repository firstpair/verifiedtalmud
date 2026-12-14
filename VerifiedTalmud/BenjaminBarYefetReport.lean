import VerifiedTalmud.Catalog
/-! 18b:11. Record the attribution that opens the paragraph. The chain has one link. The teaching itself rests on the adjacent verses. -/
namespace Talmud.BenjaminBarYefetReport
open Catalog

def words : List String := ["אמר", "רבי", "בנימין", "בר", "יפת", "אמר", "רבי", "אלעזר", "כל", "המקדש", "את", "עצמו", "בשעת", "תשמיש", "הויין", "לו", "בנים", "זכרים", "שנאמר", "(ויקרא", "יא,", "מד)", "והתקדשתם", "והייתם", "קדושים", "וסמיך", "ליה", "אשה", "כי", "תזריע:"]

abbrev source (p : Person) : Option Person := if p = «rebbi-benjamin-bar-jephet» then some «rabbi-elazar-b-pedat» else none

def inPassage (p : Person) : Bool :=
  if p = «rebbi-benjamin-bar-jephet» then decide ((words.drop 2).take 3 = ["בנימין", "בר", "יפת"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 3 = ["אמר", "רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-benjamin-bar-jephet» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 8 = ["אמר", "רבי", "בנימין", "בר", "יפת", "אמר", "רבי", "אלעזר"]) ∧
    (source «rebbi-benjamin-bar-jephet» = some «rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-benjamin-bar-jephet» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 10 = ["כל", "המקדש", "את", "עצמו", "בשעת", "תשמיש", "הויין", "לו", "בנים", "זכרים"]) ∧
    (source «rabbi-elazar-b-pedat» = none ∧ source «rebbi-benjamin-bar-jephet» ≠ source «rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenjaminBarYefetReport
