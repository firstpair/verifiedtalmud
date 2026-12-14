import VerifiedTalmud.Catalog
/-! 5a:14–15. Three “firsts” for three “firsts”: the counts match. To cut off the seed of Esau, called “the first” in Genesis; the other two are the Temple and the Messiah. Two would fall short of the three kept. -/
namespace Talmud.ThreeFirstsAgainstEsau
open Catalog

def paragraph14 : List String := ["אלא", "הני", "שלשה", "ראשון", "מיבעי", "ליה", "לכדתני", "דבי", "רבי", "ישמעאל", "דתנא", "דבי", "ר'", "ישמעאל", "בשכר", "שלשה", "ראשון", "זכו", "לשלשה", "ראשון", "להכרית", "זרעו", "של", "עשו", "לבנין", "בית", "המקדש", "ולשמו", "של", "משיח"]
def paragraph15 : List String := ["להכרית", "זרעו", "של", "עשו", "דכתיב", "(בראשית", "כה,", "כה)", "ויצא", "הראשון", "אדמוני", "כולו", "כאדרת", "שער", "ולבנין", "בית", "המקדש", "דכתיב", "(ירמיהו", "יז,", "יב)", "כסא", "כבוד", "מרום", "מראשון", "מקום", "מקדשנו", "ולשמו", "של", "משיח", "דכתיב", "(ישעיהו", "מא,", "כז)", "ראשון", "לציון", "הנה", "הנם"]

def words : List String := paragraph14 ++ paragraph15
abbrev rewarded (firstsKept firstsGiven : Nat) : Bool := firstsKept == firstsGiven

def inPassage (p : Person) : Bool :=
  if p = «esau» then decide ((words.drop 23).take 1 = ["עשו"]) else
  false

theorem textualCase  :
    (inPassage «esau» = true ∧
     (words.drop 14).take 6 = ["בשכר", "שלשה", "ראשון", "זכו", "לשלשה", "ראשון"]) ∧
    (rewarded 3 3 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «esau» = true ∧
     (words.drop 30).take 5 = ["להכרית", "זרעו", "של", "עשו", "דכתיב"]) ∧
    (rewarded 3 3 = true ∧ rewarded 2 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeFirstsAgainstEsau
