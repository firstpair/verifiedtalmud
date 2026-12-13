import VerifiedTalmud.Catalog
/-! 11b:15. Test an argument with a possible dependency on the interpretation as clouds. The two readings differ for that argument precisely when it requires clouds. Permit either of two independent arguments to suffice. On the literal-booth reading both arguments fail only if both require the cloud interpretation. The passage asks for an alternative without supplying it in this paragraph. -/
namespace Talmud.AkivaAndTheTwoMeaningsOfBooths
open Catalog

def words : List String := ["הניחא", "למ\"ד", "ענני", "כבוד", "היו", "אלא", "למ\"ד", "סוכות", "ממש", "עשו", "להם", "מאי", "איכא", "למימר", "דתניא", "(ויקרא", "כג,", "מג)", "כי", "בסוכות", "הושבתי", "את", "בני", "ישראל", "ענני", "כבוד", "היו", "דברי", "ר'", "אליעזר", "ר\"ע", "אומר", "סוכות", "ממש", "עשו", "להם", "הניחא", "לר\"א", "אלא", "לר\"ע", "מאי", "איכא", "למימר"]

def fits (clouds needsClouds : Bool) := !needsClouds || clouds

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 30).take 1 = ["ר\"ע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 29).take 1 = ["אליעזר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 24).take 6 = ["ענני", "כבוד", "היו", "דברי", "ר'", "אליעזר"] ∧
     (words.drop 30).take 6 = ["ר\"ע", "אומר", "סוכות", "ממש", "עשו", "להם"]) ∧
    (fits true n ≠ fits false n ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n m : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 36).take 7 = ["הניחא", "לר\"א", "אלא", "לר\"ע", "מאי", "איכא", "למימר"] ∧
     (words.drop 7).take 4 = ["סוכות", "ממש", "עשו", "להם"]) ∧
    ((fits false n || fits false m) = false ↔ n = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases m <;> decide

end Talmud.AkivaAndTheTwoMeaningsOfBooths
