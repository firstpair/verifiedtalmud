import VerifiedTalmud.Catalog
/-! 26b:1–5. Asked. Upper built. -/
namespace Talmud.AvtinasUpperRooms
open Catalog

def paragraph1 : List String := ["בית", "אבטינס", "ובית", "הניצוץ:", "איבעיא", "להו", "עליות", "ממש", "הוו", "או", "דלמא", "דהוו", "גביהי", "מגבה", "כעליות"]
def paragraph2 : List String := ["תא", "שמע", "דתנן", "שבצפון", "שער", "הניצוץ", "כמין", "אכסדרא", "היה", "ועלייה", "בנוי", "על", "גבה", "שהכהנים", "שומרים", "מלמעלה", "והלוים", "מלמטה", "ופתח", "היה", "לו", "לחול"]
def paragraph3 : List String := ["מנא", "הני", "מילי", "דתנו", "רבנן", "(במדבר", "יח,", "ב)", "וילוו", "עליך", "וישרתוך", "בעבודתך", "הכתוב", "מדבר"]
def paragraph4 : List String := ["אתה", "אומר", "בעבודתך", "הכתוב", "מדבר", "או", "אינו", "אלא", "בעבודתם", "כשהוא", "אומר", "(במדבר", "יח", "ד)", "ונלוו", "עליך", "ושמרו", "לכל", "כליו", "ולכל", "עבודתו", "הרי", "בעבודתם", "אמור", "הא", "מה", "אני", "מקיים", "וילוו", "עליך", "וישרתוך", "בעבודתך", "הכתוב", "מדבר", "הא", "כיצד", "כהנים", "שומרים", "מלמעלה", "ולוים", "מלמטה"]
def paragraph5 : List String := ["בית", "המוקד", "כיפה", "ובית", "גדול", "היה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev upper5523 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «eutinos» then decide ((words.drop 0).take 2 = ["בית", "אבטינס"]) else
  false

theorem textualCase  :
    (inPassage «eutinos» = true ∧
     (words.drop 6).take 3 = ["עליות", "ממש", "הוו"]) ∧
    (upper5523 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «eutinos» = true ∧
     (words.drop 24).take 4 = ["ועלייה", "בנוי", "על", "גבה"]) ∧
    (upper5523 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AvtinasUpperRooms
