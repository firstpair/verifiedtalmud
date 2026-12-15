import VerifiedTalmud.Catalog
/-! 6a:1–2. The flags mark an offering made piggul and a vow paid late. Ben Azzai expounds the word “it” in the piggul verse. A piggul offering is not accepted, but the offering of one who was late in paying his vow is still accepted. -/
namespace Talmud.LateVowStillAccepted
open Catalog

def paragraph1 : List String := ["מדבן", "עזאי", "נפקא", "דתניא", "בן", "עזאי", "אומר", "(ויקרא", "ז,", "ל)", "אותו"]
def paragraph2 : List String := ["מה", "ת\"ל", "לפי", "שנא'", "(דברים", "כג,", "כב)", "לא", "תאחר", "לשלמו", "שומע", "אני", "אף", "מאחר", "נדרו", "בבל", "ירצה", "ת\"ל", "אותו", "אותו", "בלא", "ירצה", "ואין", "מאחר", "נדרו", "בלא", "ירצה"]

def words : List String := paragraph1 ++ paragraph2
abbrev accepted (piggul late : Bool) : Bool := !piggul

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 4).take 2 = ["בן", "עזאי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 4).take 3 = ["בן", "עזאי", "אומר"]) ∧
    (accepted true l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 30).take 8 = ["אותו", "בלא", "ירצה", "ואין", "מאחר", "נדרו", "בלא", "ירצה"]) ∧
    (accepted false true = true ∧ accepted true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LateVowStillAccepted
