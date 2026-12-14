import VerifiedTalmud.Catalog
/-! 17a:21–22. The thread of sky-blue wool for the thread and the phylactery strap for the shoe strap, one each. The flags mark phylacteries of the head and of the arm. Rabbi Eliezer the Great, written by abbreviation with his epithet, names the head phylacteries. -/
namespace Talmud.ThreadAndStrapForAbraham
open Catalog

def paragraph21 : List String := ["דרש", "רבא", "בשכר", "שאמר", "אברהם", "אבינו", "(בראשית", "יד,", "כג)", "אם", "מחוט", "ועד", "שרוך", "נעל", "זכו", "בניו", "לב'", "מצות", "חוט", "של", "תכלת", "ורצועה", "של", "תפלין"]
def paragraph22 : List String := ["בשלמא", "רצועה", "של", "תפלין", "דכתיב", "(דברים", "כח,", "י)", "וראו", "כל", "עמי", "הארץ", "כי", "שם", "ה'", "נקרא", "עליך", "ותניא", "ר\"א", "הגדול", "אומר", "אלו", "תפלין", "שבראש"]

def words : List String := paragraph21 ++ paragraph22
abbrev rewards (thread strap : Nat) : Nat := thread + strap
abbrev nameSeen (headTefillin armTefillin : Bool) := headTefillin

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["דרש", "רבא"]) else
  if p = «abraham» then decide ((words.drop 4).take 2 = ["אברהם", "אבינו"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 42).take 2 = ["ר\"א", "הגדול"]) else
  false

theorem textualCase (t s : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 9 = ["אם", "מחוט", "ועד", "שרוך", "נעל", "זכו", "בניו", "לב'", "מצות"]) ∧
    (t = 1 → s = 1 → rewards t s = 2) := by
  refine ⟨by decide, ?_⟩
  unfold rewards
  omega

theorem consequence (h a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abraham» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 45).take 3 = ["אלו", "תפלין", "שבראש"]) ∧
    (nameSeen h a = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

end Talmud.ThreadAndStrapForAbraham
