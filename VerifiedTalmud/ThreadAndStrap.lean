import VerifiedTalmud.Catalog
/-! 89a:1–2. One mitzva for each: the sky-blue thread of the ritual fringes and the strap of the phylacteries. Rabbi Eliezer the Great reads “all the peoples shall see the name of the Lord upon you” as the phylacteries of the head; the thread remains to be explained, so one of the two benefits is established here. -/
namespace Talmud.ThreadAndStrap
open Catalog

def paragraph1 : List String := ["(בראשית", "יד,", "כג)", "אם", "מחוט", "ועד", "שרוך", "נעל", "זכו", "בניו", "לשתי", "מצות", "לחוט", "של", "תכלת", "ורצועה", "של", "תפילין"]
def paragraph2 : List String := ["בשלמא", "רצועה", "של", "תפילין", "כתיב", "(דברים", "כח,", "י)", "וראו", "כל", "עמי", "הארץ", "כי", "שם", "ה'", "נקרא", "עליך", "ותניא", "ר'", "אליעזר", "הגדול", "אומר", "אלו", "תפילין", "שבראש", "אלא", "חוט", "של", "תכלת", "מאי", "היא"]

def words : List String := paragraph1 ++ paragraph2
abbrev mitzvot (thread strap : Nat) : Nat := thread + strap

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 37).take 1 = ["אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 4 = ["זכו", "בניו", "לשתי", "מצות"]) ∧
    (mitzvot 1 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 36).take 7 = ["ר'", "אליעזר", "הגדול", "אומר", "אלו", "תפילין", "שבראש"]) ∧
    (mitzvot 1 0 = 1 ∧ mitzvot 1 1 > mitzvot 1 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreadAndStrap
