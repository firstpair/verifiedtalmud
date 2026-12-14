import VerifiedTalmud.Catalog
/-! 64a:4–5. The number counts admissions; each is worth a hundred witnesses, as the Tosefta Rabbi Abba cites says. The flags mark the third party’s word and that the matter can be forgiven. Money may be forgiven, so the third party is believed there; this does not carry over to divorce. -/
namespace Talmud.AdmissionLikeAHundredWitnesses
open Catalog

def paragraph4 : List String := ["מתיב", "ר'", "אבא", "הודאת", "בעל", "דין", "כמאה", "עדים", "דמי", "ושליש", "נאמן", "משניהם", "כיצד", "זה", "אומר", "כך", "וזה", "אומר", "כך", "שליש", "נאמן"]
def paragraph5 : List String := ["שאני", "ממון", "דאיתיהיב", "למחילה"]

def words : List String := paragraph4 ++ paragraph5
abbrev weightOf (admissions : Nat) : Nat := 100 * admissions
abbrev believed (thirdParty forgivable : Bool) : Bool := thirdParty && forgivable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 3 = ["מתיב", "ר'", "אבא"]) else
  false

theorem textualCase (a : Nat) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 3).take 5 = ["הודאת", "בעל", "דין", "כמאה", "עדים"]) ∧
    (weightOf 1 = 100 ∧ weightOf a < weightOf (a + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold weightOf
  omega

theorem consequence (t : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 21).take 4 = ["שאני", "ממון", "דאיתיהיב", "למחילה"]) ∧
    (believed true true = true ∧ believed t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AdmissionLikeAHundredWitnesses
