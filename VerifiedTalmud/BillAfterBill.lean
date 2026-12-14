import VerifiedTalmud.Catalog
/-! 50a:6–7. The flags mark the view of Rabban Gamliel (of Yavneh) and a prior bill. He holds that nothing follows a bill; the Sages allow a bill after a bill. After levirate betrothal and a bill she still needs ḥalitza, since the levirate bond remains. The flags mark the levirate betrothal and the bill. -/
namespace Talmud.BillAfterBill
open Catalog

def paragraph6 : List String := ["מתני׳", "רבן", "גמליאל", "אומר", "אין", "גט", "אחר", "גט", "ולא", "מאמר", "אחר", "מאמר", "ולא", "בעילה", "אחר", "בעילה", "ולא", "חליצה", "אחר", "חליצה", "וחכמים", "אומרים", "יש", "גט", "אחר", "גט", "ויש", "מאמר", "אחר", "מאמר", "אבל", "לא", "אחר", "בעילה", "ולא", "אחר", "חליצה", "כלום"]
def paragraph7 : List String := ["כיצד", "עשה", "מאמר", "ביבמתו", "ונתן", "לה", "גט", "צריכה", "הימנו", "חליצה", "עשה", "מאמר", "וחליצה", "צריכה", "הימנו", "גט", "עשה", "מאמר", "ובעל", "הרי", "זו", "כמצותה"]

def words : List String := paragraph6 ++ paragraph7
abbrev effectiveSecond (gamlielView afterGet : Bool) := !gamlielView || !afterGet
abbrev needsChalitza (betrothal gaveGet : Bool) := betrothal && gaveGet

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 1).take 3 = ["רבן", "גמליאל", "אומר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 4).take 4 = ["אין", "גט", "אחר", "גט"]) ∧
    (effectiveSecond g false = true ∧ effectiveSecond g true = !g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 39).take 9 = ["עשה", "מאמר", "ביבמתו", "ונתן", "לה", "גט", "צריכה", "הימנו", "חליצה"]) ∧
    (needsChalitza true g = g ∧ needsChalitza false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BillAfterBill
