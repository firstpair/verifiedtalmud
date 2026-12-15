import VerifiedTalmud.Catalog
/-! 65a:4–7. Count the public questions after dark. Bundling while attached is preparation before the festival. Apply the explicit threefold instruction to each subject, including permission to reap. -/
namespace Talmud.OmerQuestionsAndRepetitions
open Catalog

def paragraph4 : List String := ["מתני׳", "כיצד", "הן", "עושין", "שלוחי", "בית", "דין", "יוצאין", "מערב", "יום", "טוב", "ועושין", "אותן", "כריכות", "במחובר", "לקרקע", "כדי", "שיהא", "נוח", "לקצור", "כל", "העיירות", "הסמוכות", "לשם", "מתכנסות", "לשם", "כדי", "שיהא", "נקצר", "בעסק", "גדול"]
def paragraph5 : List String := ["כיון", "שהחשיכה", "אומר", "להן", "בא", "השמש", "אומר", "הין", "בא", "השמש", "אומר", "הין", "מגל", "זו", "אומר", "הין", "מגל", "זו", "אומר", "הין", "קופה", "זו", "אומר", "הין", "קופה", "זו", "אומר", "הין"]
def paragraph6 : List String := ["בשבת", "אומר", "להן", "שבת", "זו", "אמר", "הין", "שבת", "זו", "אמר", "הין", "אקצור", "והם", "אומרים", "לו", "קצור", "אקצור", "והם", "אומרים", "לו", "קצור"]
def paragraph7 : List String := ["שלש", "פעמים", "על", "כל", "דבר", "ודבר", "והן", "אומרים", "לו", "הין", "הין", "הין", "כל", "כך", "למה", "(לי)", "מפני", "הבייתוסים", "שהיו", "אומרים", "אין", "קצירת", "העומר", "במוצאי", "יו\"ט:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev prompts (sabbath : Bool) := ["sunset","sickle","basket"] ++ (if sabbath then ["Sabbath"] else []) ++ ["reap"]
abbrev calls (s : Bool) := (prompts s).length * 3

theorem textualCase  :
    ((words.drop 11).take 5 = ["ועושין", "אותן", "כריכות", "במחובר", "לקרקע"] ∧
     (words.drop 31).take 6 = ["כיון", "שהחשיכה", "אומר", "להן", "בא", "השמש"] ∧
     (words.drop 43).take 4 = ["מגל", "זו", "אומר", "הין"] ∧
     (words.drop 51).take 4 = ["קופה", "זו", "אומר", "הין"]) ∧
    ((prompts false).take 3 = ["sunset","sickle","basket"] ∧ (prompts false).getLast? = some "reap") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 59).take 5 = ["בשבת", "אומר", "להן", "שבת", "זו"] ∧
     (words.drop 80).take 6 = ["שלש", "פעמים", "על", "כל", "דבר", "ודבר"] ∧
     (words.drop 96).take 2 = ["מפני", "הבייתוסים"]) ∧
    (calls false = 12 ∧ calls true = calls false + 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OmerQuestionsAndRepetitions
