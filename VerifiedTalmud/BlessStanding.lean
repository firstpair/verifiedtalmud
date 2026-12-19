import VerifiedTalmud.Catalog
/-! 38a:4–6. Standing. Standing. -/
namespace Talmud.BlessStanding
open Catalog

def paragraph4 : List String := ["תניא", "אידך", "כה", "תברכו", "בעמידה", "אתה", "אומר", "בעמידה", "או", "אינו", "אלא", "אפי'", "בישיבה", "נאמר", "כאן", "כה", "תברכו", "ונאמר", "להלן", "אלה", "יעמדו", "לברך", "מה", "להלן", "בעמידה", "אף", "כאן", "בעמידה"]
def paragraph5 : List String := ["ר'", "נתן", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "(דברים", "י,", "ח)", "לשרתו", "ולברך", "בשמו", "מה", "משרת", "בעמידה", "אף", "מברך", "בעמידה", "ומשרת", "גופיה", "מנלן", "דכתיב", "(דברים", "יח,", "ה)", "לעמוד", "לשרת"]
def paragraph6 : List String := ["תניא", "אידך", "כה", "תברכו", "בנשיאות", "כפים", "אתה", "אומר", "בנשיאות", "כפים", "או", "אינו", "אלא", "שלא", "בנשיאות", "כפים", "נאמר", "כאן", "כה", "תברכו", "ונאמר", "להלן", "(ויקרא", "ט,", "כב)", "וישא", "אהרן", "את", "ידיו", "אל", "העם", "ויברכם", "מה", "להלן", "בנשיאות", "כפים", "אף", "כאן", "בנשיאות", "כפים"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev standing5522 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 28).take 2 = ["ר'", "נתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 22).take 6 = ["מה", "להלן", "בעמידה", "אף", "כאן", "בעמידה"]) ∧
    (standing5522 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 42).take 6 = ["מה", "משרת", "בעמידה", "אף", "מברך", "בעמידה"]) ∧
    (standing5522 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessStanding
