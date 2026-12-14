import VerifiedTalmud.Catalog
/-! 25b:3–5. Within the proposed readings of the sages, polarity records availability of both affirmation and negation. Time records availability of both past and future forms. The two tests fail together precisely when the positive and negative alternatives are unavailable as a pair. -/
namespace Talmud.RavShmuelOathSymmetry
open Catalog

def paragraph3 : List String := ["נימא", "רב", "דאמר", "כר'", "יהודה", "בן", "בתירא", "ושמואל", "דאמר", "כרבנן"]
def paragraph4 : List String := ["אליבא", "דרבי", "יהודה", "בן", "בתירא", "כולי", "עלמא", "לא", "פליגי", "השתא", "לאו", "והן", "לא", "בעי", "להבא", "ולשעבר", "בעי"]
def paragraph5 : List String := ["כי", "פליגי", "אליבא", "דרבנן", "שמואל", "כרבנן", "ורב", "כי", "לא", "מחייבי", "רבנן", "בלאו", "והן", "דכתיב", "(ויקרא", "ה,", "ד)", "להרע", "או", "להיטיב", "בהדיא", "אבל", "להבא", "ולשעבר", "דמריבויא", "דקראי", "אתו", "מחייבי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
def meetsTest (p : Person) (polarity time : Bool) : Bool := polarity && (decide (p = «rav») || time)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 33).take 1 = ["ורב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 31).take 1 = ["שמואל"]) else
  false

theorem textualCase (a t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 7 = ["כי", "פליגי", "אליבא", "דרבנן", "שמואל", "כרבנן", "ורב"] ∧
     (words.drop 24).take 2 = ["להבא", "ולשעבר"]) ∧
    (meetsTest «rav» a t ≠ meetsTest «shmuel-(amora)» a t ↔ a = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

theorem consequence (a t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 44).take 4 = ["להרע", "או", "להיטיב", "בהדיא"] ∧
     (words.drop 51).take 3 = ["דמריבויא", "דקראי", "אתו"]) ∧
    (meetsTest «rav» a t = false ∧ meetsTest «shmuel-(amora)» a t = false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

end Talmud.RavShmuelOathSymmetry
