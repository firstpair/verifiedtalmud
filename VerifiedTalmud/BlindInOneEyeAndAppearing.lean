import VerifiedTalmud.Catalog
/-! 2b:12–13. One sees with two eyes, so one appears with two eyes; one who sees with one eye is exempt. The flag marks the final version of the mishna, in which the half-slave’s master is compelled to free him. Ravina’s exemption follows the first version. -/
namespace Talmud.BlindInOneEyeAndAppearing
open Catalog

def paragraph12 : List String := ["דתניא", "יוחנן", "בן", "דהבאי", "אומר", "משום", "רבי", "יהודה", "סומא", "באחת", "מעיניו", "פטור", "מן", "הראייה", "שנאמר", "{שמות", "כג", "}", "יראה", "יראה", "כדרך", "שבא", "לראות", "כך", "בא", "ליראות", "מה", "לראות", "בשתי", "עיניו", "אף", "ליראות", "בשתי", "עיניו"]
def paragraph13 : List String := ["ואיבעית", "אימא", "לעולם", "לאיתויי", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "ודקא", "קשיא", "לך", "דרבינא", "לא", "קשיא", "כאן", "במשנה", "ראשונה", "כאן", "במשנה", "אחרונה"]

def words : List String := paragraph12 ++ paragraph13
abbrev obligedToAppear (eyesSeeing : Nat) : Bool := decide (eyesSeeing = 2)
abbrev halfSlaveObliged (lastVersion : Bool) : Bool := lastVersion

def inPassage (p : Person) : Bool :=
  if p = «yohanan-b-dahavai» then decide ((words.drop 1).take 3 = ["יוחנן", "בן", "דהבאי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 3 = ["משום", "רבי", "יהודה"]) else
  if p = «ravina-(i)» then decide ((words.drop 47).take 1 = ["דרבינא"]) else
  false

theorem textualCase  :
    (inPassage «yohanan-b-dahavai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 26).take 8 = ["מה", "לראות", "בשתי", "עיניו", "אף", "ליראות", "בשתי", "עיניו"]) ∧
    (obligedToAppear 2 = true ∧ obligedToAppear 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «yohanan-b-dahavai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 50).take 6 = ["כאן", "במשנה", "ראשונה", "כאן", "במשנה", "אחרונה"]) ∧
    (halfSlaveObliged v = v ∧ obligedToAppear 0 = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BlindInOneEyeAndAppearing
