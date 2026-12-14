import VerifiedTalmud.Catalog
/-! 69a:8–10. The first flag chooses Rabbi Eliezer’s view, as Rabbi Elazar explains it; the second records that the father is a mamzer. “Of his” makes the child follow the flawed parent. For them the offspring of a Canaanite maidservant is like an animal’s offspring and takes none of the father’s status. -/
namespace Talmud.MamzerSlaveFollowsTheFlaw
open Catalog

def paragraph8 : List String := ["רבי", "אליעזר", "אומר", "הרי", "זה", "עבד", "ממזר", "אמר", "ר'", "אלעזר", "מאי", "טעמיה", "דרבי", "אליעזר", "דאמר", "קרא", "(דברים", "כג,", "ג)", "לו", "הלך", "אחר", "פסולו"]
def paragraph9 : List String := ["ורבנן", "ההוא", "בישראל", "שנשא", "ממזרת", "סלקא", "דעתך", "אמינא", "(במדבר", "ד,", "ב)", "למשפחותם", "לבית", "אבותם", "כתיב", "אתא", "לו", "אפקיה"]
def paragraph10 : List String := ["ורבי", "אליעזר", "לאו", "אע\"ג", "דכתב", "למשפחותם", "לבית", "אבותם", "אתא", "לו", "אפקיה", "הכא", "נמי", "אף", "ע\"ג", "דכתיב", "(שמות", "כא,", "ד)", "האשה", "וילדיה", "תהיה", "לאדוניה", "אתא", "לו", "אפקיה", "ורבנן", "כל", "ולד", "במעי", "שפחה", "כנענית", "כולד", "במעי", "בהמה", "דמי"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev mamzerSlave (eliezerView fatherMamzer : Bool) := eliezerView && fatherMamzer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 4 = ["רבי", "אליעזר", "אומר", "הרי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 9).take 3 = ["אלעזר", "מאי", "טעמיה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 19).take 4 = ["לו", "הלך", "אחר", "פסולו"]) ∧
    (mamzerSlave true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 68).take 9 = ["כל", "ולד", "במעי", "שפחה", "כנענית", "כולד", "במעי", "בהמה", "דמי"]) ∧
    (mamzerSlave false true = false ∧ mamzerSlave true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MamzerSlaveFollowsTheFlaw
