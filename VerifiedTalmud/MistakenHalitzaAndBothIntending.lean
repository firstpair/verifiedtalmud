import VerifiedTalmud.Catalog
/-! 106a:1–2. The first flag says the yavam intends to release her, the second that she intends it. In Reish Lakish’s case he was told the ḥalitza would marry her, so he did not intend release. He teaches that ḥalitza is invalid unless both intend it, so Reish Lakish’s case cannot be valid. ר״ל is Reish Lakish, as the English has. -/
namespace Talmud.MistakenHalitzaAndBothIntending
open Catalog

def paragraph1 : List String := ["תנו", "רבנן", "חליצה", "מוטעת", "כשרה", "אי", "זו", "היא", "חליצה", "מוטעת", "אמר", "ר\"ל", "כל", "שאומרים", "לו", "חלוץ", "ובכך", "אתה", "כונסה"]
def paragraph2 : List String := ["אמר", "ליה", "רבי", "יוחנן", "אני", "שונה", "בין", "שנתכוון", "הוא", "ולא", "נתכוונה", "היא", "בין", "שנתכוונה", "היא", "ולא", "נתכוון", "הוא", "חליצתה", "פסולה", "עד", "שיתכוונו", "שניהם", "כאחד", "ואת", "אמרת", "חליצתה", "כשירה"]

def words : List String := paragraph1 ++ paragraph2
abbrev valid (heIntends sheIntends : Bool) : Bool := heIntends && sheIntends

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 7 = ["כל", "שאומרים", "לו", "חלוץ", "ובכך", "אתה", "כונסה"]) ∧
    (valid false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 4 = ["עד", "שיתכוונו", "שניהם", "כאחד"]) ∧
    (valid true s = s ∧ valid h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.MistakenHalitzaAndBothIntending
