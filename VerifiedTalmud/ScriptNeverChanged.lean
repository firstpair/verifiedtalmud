import VerifiedTalmud.Catalog
/-! 22a:5. Record the attribution as stated. The paragraph spells his name אליעזר. He is the last link named for this view of the script. -/
namespace Talmud.ScriptNeverChanged
open Catalog

def words : List String := ["רשב\"א", "אומר", "משום", "ר'", "אליעזר", "בן", "פרטא", "שאמר", "משום", "רבי", "אלעזר", "המודעי", "כתב", "זה", "לא", "נשתנה", "כל", "עיקר", "שנאמר", "(שמות", "כז,", "י)", "ווי", "העמודים", "מה", "עמודים", "לא", "נשתנו", "אף", "ווים", "לא", "נשתנו", "ואומר", "(אסתר", "ח,", "ט)", "ואל", "היהודים", "ככתבם", "וכלשונם", "מה", "לשונם", "לא", "נשתנה", "אף", "כתבם", "לא", "נשתנה"]

abbrev source (p : Person) : Option Person := if p = «rabbi-elazar-b-parta» then some «rabbi-elazar-hamodai» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-parta» then decide ((words.drop 4).take 3 = ["אליעזר", "בן", "פרטא"]) else
  if p = «rabbi-elazar-hamodai» then decide ((words.drop 10).take 2 = ["אלעזר", "המודעי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-parta» = true ∧
     inPassage «rabbi-elazar-hamodai» = true ∧
     (words.drop 7).take 5 = ["שאמר", "משום", "רבי", "אלעזר", "המודעי"]) ∧
    (source «rabbi-elazar-b-parta» = some «rabbi-elazar-hamodai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-parta» = true ∧
     inPassage «rabbi-elazar-hamodai» = true ∧
     (words.drop 12).take 6 = ["כתב", "זה", "לא", "נשתנה", "כל", "עיקר"]) ∧
    (source «rabbi-elazar-hamodai» = none ∧ source «rabbi-elazar-b-parta» ≠ source «rabbi-elazar-hamodai») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScriptNeverChanged
