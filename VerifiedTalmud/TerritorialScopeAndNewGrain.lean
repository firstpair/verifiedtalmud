import VerifiedTalmud.Catalog
/-! 37a:5–9. Use the analogy to personal duties and set special exceptions aside for the first comparison. Test the proposed stringent reading of Eliezer against the first opinion. Leave the choice of reading open. -/
namespace Talmud.TerritorialScopeAndNewGrain
open Catalog

def paragraph5 : List String := ["בארץ", "יכול", "כל", "המצות", "כולן", "לא", "יהו", "נוהגים", "אלא", "בארץ", "ת\"ל", "(דברים", "יב,", "א)", "כל", "הימים", "אשר", "אתם", "חיים", "על", "האדמה", "אי", "כל", "הימים", "יכול", "יהו", "נוהגים", "בין", "בארץ", "בין", "בח\"ל", "ת\"ל", "בארץ"]
def paragraph6 : List String := ["אחר", "שריבה", "הכתוב", "ומיעט", "צא", "ולמד", "ממה", "שאמור", "בענין", "(דברים", "יב,", "ב)", "אבד", "תאבדון", "את", "כל", "המקומות", "אשר", "עבדו", "שם", "וגו'", "מה", "עבודת", "כוכבים", "מיוחדת", "שהיא", "חובת", "הגוף", "ונוהגת", "בין", "בארץ", "בין", "בחוץ", "לארץ", "אף", "כל", "שהיא", "חובת", "הגוף", "נוהגת", "בין", "בארץ", "בין", "בח\"ל"]
def paragraph7 : List String := ["חוץ", "מן", "הערלה", "והכלאים", "איבעיא", "להו", "ר\"א", "לקולא", "פליג", "או", "לחומרא", "פליג"]
def paragraph8 : List String := ["לחומרא", "פליג", "וה\"ק", "ת\"ק", "חוץ", "מן", "הערלה", "ומן", "הכלאים", "דהלכתא", "גמירי", "לה", "אע\"ג", "דאיכא", "למימר", "חובת", "קרקע", "היא", "אבל", "חדש", "בארץ", "אין", "בח\"ל", "לא"]
def paragraph9 : List String := ["מ\"ט", "מושב", "לאחר", "ירושה", "וישיבה", "משמע"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev appliesTo (inside personal exception : Bool) := inside || personal || exception

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 83).take 1 = ["ר\"א"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 10 = ["בארץ", "יכול", "כל", "המצות", "כולן", "לא", "יהו", "נוהגים", "אלא", "בארץ"] ∧
     (words.drop 67).take 10 = ["אף", "כל", "שהיא", "חובת", "הגוף", "נוהגת", "בין", "בארץ", "בין", "בח\"ל"]) ∧
    (appliesTo true p false = true ∧ appliesTo false p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 77).take 12 = ["חוץ", "מן", "הערלה", "והכלאים", "איבעיא", "להו", "ר\"א", "לקולא", "פליג", "או", "לחומרא", "פליג"] ∧
     (words.drop 107).take 6 = ["אבל", "חדש", "בארץ", "אין", "בח\"ל", "לא"] ∧
     (words.drop 114).take 5 = ["מושב", "לאחר", "ירושה", "וישיבה", "משמע"]) ∧
    (appliesTo i false true ≠ appliesTo i false false ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TerritorialScopeAndNewGrain
