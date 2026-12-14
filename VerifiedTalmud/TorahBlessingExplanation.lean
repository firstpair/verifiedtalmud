import VerifiedTalmud.Catalog
/-! 81a:4–5. The flags record an attempt by the sages, by the prophets, and the divine statement. Only the last flag matters. Rav identifies the content of the answer as failing to bless before Torah study. -/
namespace Talmud.TorahBlessingExplanation
open Catalog

def paragraph4 : List String := ["רבינא", "אומר", "שאין", "מברכין", "בתורה", "תחלה", "דאמר", "רב", "יהודה", "אמר", "רב", "מאי", "דכתיב", "(ירמיהו", "ט,", "יא)", "מי", "האיש", "החכם", "ויבן", "את", "זאת", "דבר", "זה", "נשאל", "לחכמים", "ולנביאים", "ולא", "פירשוהו"]
def paragraph5 : List String := ["עד", "שפירשו", "הקב\"ה", "בעצמו", "דכתיב", "(ירמיהו", "ט,", "יב)", "ויאמר", "ה'", "על", "עזבם", "את", "תורתי", "וגו'", "היינו", "לא", "שמעו", "בקולי", "היינו", "לא", "הלכו", "בה", "אמר", "רב", "יהודה", "אמר", "רב", "שאין", "מברכין", "בתורה", "תחלה"]

def words : List String := paragraph4 ++ paragraph5
abbrev explained (sages prophets divine : Bool) := divine

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 3 = ["יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 10).take 3 = ["רב", "מאי", "דכתיב"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 7 = ["דבר", "זה", "נשאל", "לחכמים", "ולנביאים", "ולא", "פירשוהו"]) ∧
    (explained s p false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (s p d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 4 = ["שאין", "מברכין", "בתורה", "תחלה"]) ∧
    (explained s p d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> cases d <;> decide

end Talmud.TorahBlessingExplanation
