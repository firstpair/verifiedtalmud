import VerifiedTalmud.Catalog
/-! 35a:1–3. The flag says the person is a man; mitzva 0 is procreation, mitzva 1 one that binds men only. Rabbi Yoḥanan ben Beroka reads “and God blessed them” as binding both. The first flag says the person is a man, the second that he has the means to act on his own. Without the verse one might exempt a woman, who lacks the means, from fearing her parents. -/
namespace Talmud.ProcreationAndFearNeedBothVerses
open Catalog

def paragraph1 : List String := ["ולרבי", "יוחנן", "בן", "ברוקא", "דאמר", "על", "שניהם", "הוא", "אומר", "(בראשית", "א,", "כח)", "ויברך", "אותם", "אלהים", "פרו", "ורבו", "מאי", "איכא", "למימר", "משום", "דהוה", "ת\"ת", "ופדיון", "הבן", "שני", "כתובים", "הבאים", "כאחד", "וכל", "שני", "כתובים", "הבאים", "כאחד", "אין", "מלמדין"]
def paragraph2 : List String := ["ולרבי", "יוחנן", "בן", "ברוקא", "נמי", "ניהוו", "פריה", "ורביה", "ומורא", "שני", "כתובים", "הבאים", "כאחד", "ואין", "מלמדין", "צריכי", "דאי", "כתב", "רחמנא", "מורא", "ולא", "כתב", "פריה", "ורביה", "הוה", "אמינא", "וכבשוה", "אמר", "רחמנא", "איש", "דדרכו", "לכבש", "אין", "אשה", "דאין", "דרכה", "לכבש", "לא"]
def paragraph3 : List String := ["ואי", "כתב", "פריה", "ורביה", "ולא", "כתב", "מורא", "ה\"א", "איש", "דסיפק", "בידו", "לעשות", "אין", "אשה", "דאין", "סיפק", "בידה", "לעשות", "לא", "וכיון", "דאין", "סיפק", "בידה", "לעשות", "לא", "תתחייב", "כלל", "צריכא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev obligated (man : Bool) (mitzva : Nat) : Bool := man || mitzva == 0
abbrev wouldExempt (man hasMeans : Bool) : Bool := !man && !hasMeans

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 1).take 3 = ["יוחנן", "בן", "ברוקא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 5).take 4 = ["על", "שניהם", "הוא", "אומר"]) ∧
    (obligated m 0 = true ∧ obligated m 1 = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yohanan-b-berokah» = true ∧
     (words.drop 82).take 11 = ["איש", "דסיפק", "בידו", "לעשות", "אין", "אשה", "דאין", "סיפק", "בידה", "לעשות", "לא"]) ∧
    (wouldExempt false false = true ∧ wouldExempt true false = false ∧ wouldExempt false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProcreationAndFearNeedBothVerses
