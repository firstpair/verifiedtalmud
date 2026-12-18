import VerifiedTalmud.Catalog
/-! 4b:1–2. In the reply on behalf of Mar bar Rav Ashi, a mere repetition is accepted only where there is no independent explanation. The opening concerns release at adulthood. If the wording does independent work, the reply prefers it regardless of the proposed inference. This does not deny the inference itself. -/
namespace Talmud.MarBarAshiAndAnApparentlyRedundantVerse
open Catalog

def paragraph1 : List String := ["קמ\"ל", "(שמות", "כא,", "יא)", "ויצאה", "חנם", "כו'"]
def paragraph2 : List String := ["ולמר", "בר", "רב", "אשי", "דאמר", "ולאו", "ק\"ו", "הוא", "הא", "אמרינן", "מילתא", "דאתיא", "בק\"ו", "טרח", "וכתב", "לה", "קרא", "ה\"מ", "היכא", "דליכא", "לשנויי", "אבל", "היכא", "דאיכא", "לשנויי", "משנינן:"]

def words : List String := paragraph1 ++ paragraph2
abbrev repeated1448 (inferred independent : Bool) := inferred && !independent

def inPassage (p : Person) : Bool :=
  if p = «mar-b-rav-ashi» then decide ((words.drop 7).take 4 = ["ולמר", "בר", "רב", "אשי"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 4).take 2 = ["ויצאה", "חנם"] ∧
     (words.drop 7).take 8 = ["ולמר", "בר", "רב", "אשי", "דאמר", "ולאו", "ק\"ו", "הוא"] ∧
     (words.drop 24).take 4 = ["ה\"מ", "היכא", "דליכא", "לשנויי"]) ∧
    (repeated1448 true i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (f : Bool) :
    (inPassage «mar-b-rav-ashi» = true ∧
     (words.drop 28).take 5 = ["אבל", "היכא", "דאיכא", "לשנויי", "משנינן:"]) ∧
    (repeated1448 f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MarBarAshiAndAnApparentlyRedundantVerse
