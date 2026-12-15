import VerifiedTalmud.Catalog
/-! 81b:19–20. The paths through private fields were not Joshua’s; Solomon said that one. Ten plus Solomon’s make eleven. King Solomon; anyone the model marks as its author is he. The baraita adds that one whose produce is harvested should let people pass. -/
namespace Talmud.ElevenConditionsAndSolomonsPaths
open Catalog

def paragraph19 : List String := ["אמרי", "עשרה", "הני", "חד", "סרי", "הויין", "מהלכין", "בשבילי", "הרשות", "שלמה", "אמרה"]
def paragraph20 : List String := ["כדתניא", "הרי", "שכלו", "פירותיו", "מן", "השדה", "ואינו", "מניח", "בני", "אדם", "ליכנס", "בתוך", "שדהו", "מה", "הבריות", "אומרות", "עליו", "מה", "הנאה", "יש", "לפלוני", "ומה", "הבריות", "מזיקות", "לו", "עליו", "הכתוב", "אומר", "מהיות", "טוב", "אל", "תקרי", "רע", "ומי", "כתיב", "מהיות", "טוב", "אל", "תקרי", "רע", "אין", "כתיב", "כי", "האי", "גוונא", "(משלי", "ג,", "כז)", "אל", "תמנע", "טוב", "מבעליו", "בהיות", "לאל", "ידך", "לעשות"]

def words : List String := paragraph19 ++ paragraph20
abbrev joshua : Nat := 10
abbrev listed : Nat := joshua + 1
abbrev letPass (harvested : Bool) : Bool := harvested
abbrev author (p : Person) : Bool := decide (p = «king-solomon»)

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 9).take 2 = ["שלמה", "אמרה"]) else
  false

theorem textualCase  :
    (inPassage «king-solomon» = true ∧
     (words.drop 0).take 6 = ["אמרי", "עשרה", "הני", "חד", "סרי", "הויין"]) ∧
    (listed = 11 ∧ listed - 1 = joshua) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-solomon» = true ∧
     (words.drop 6).take 5 = ["מהלכין", "בשבילי", "הרשות", "שלמה", "אמרה"]) ∧
    (∀ p : Person, author p = true → p = «king-solomon») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.ElevenConditionsAndSolomonsPaths
