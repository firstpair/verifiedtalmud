import VerifiedTalmud.Catalog
/-! 42a:2–4. A positive commandment and also a prohibition. The first flag marks the word leimor, saying; the second reads it as lo emor, say no. -/
namespace Talmud.SayingMeansSayNo
open Catalog

def paragraph2 : List String := ["אין", "לי", "אלא", "בעשה", "בלא", "תעשה", "מנין", "ת\"ל", "(ויקרא", "כב,", "א)", "וידבר", "ה'", "אל", "משה", "לאמר", "לימד", "על", "כל", "הפרשה", "כולה", "שיהא", "בלא", "תעשה", "דברי", "רבי", "יהודה"]
def paragraph3 : List String := ["אמר", "לו", "רבי", "לבר", "קפרא", "מאי", "משמע"]
def paragraph4 : List String := ["אמר", "לו", "דכתיב", "לאמר", "לא", "נאמר", "בדברים"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev counts (yehudaView : Bool) : Nat := if yehudaView then 2 else 1
abbrev negativeFrom (leimor readLo : Bool) : Bool := leimor && readLo

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 1 = ["יהודה"]) else
  if p = «rabi» then decide ((words.drop 27).take 3 = ["אמר", "לו", "רבי"]) else
  if p = «bar-kappara» then decide ((words.drop 31).take 1 = ["קפרא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 0).take 7 = ["אין", "לי", "אלא", "בעשה", "בלא", "תעשה", "מנין"]) ∧
    (counts true = 2 ∧ counts false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 36).take 5 = ["דכתיב", "לאמר", "לא", "נאמר", "בדברים"]) ∧
    (negativeFrom true r = r ∧ negativeFrom false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SayingMeansSayNo
