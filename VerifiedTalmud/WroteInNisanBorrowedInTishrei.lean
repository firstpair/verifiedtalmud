import VerifiedTalmud.Catalog
/-! 12b:19–21. The first flag says the document is flawed (it was lost), the second that it carries a lien. He may have written it in Nisan and borrowed only in Tishrei, and would seize from buyers unlawfully. Other documents are not flawed; these lost ones are. Only a flawed document with a lien is suspected. -/
namespace Talmud.WroteInNisanBorrowedInTishrei
open Catalog

def paragraph19 : List String := ["לעולם", "כשחייב", "מודה", "והכא", "היינו", "טעמא", "דחיישינן", "שמא", "כתב", "ללות", "בניסן", "ולא", "לוה", "עד", "תשרי", "ואתי", "למטרף", "לקוחות", "שלא", "כדין"]
def paragraph20 : List String := ["אי", "הכי", "כל", "שטרי", "דאתו", "לקמן", "ניחוש", "להו", "הכי"]
def paragraph21 : List String := ["כל", "שטרי", "לא", "ריעי", "הני", "ריעי"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev suspectDocument (flawed hasLien : Bool) : Bool := flawed && hasLien

theorem textualCase  :
    ((words.drop 7).take 8 = ["שמא", "כתב", "ללות", "בניסן", "ולא", "לוה", "עד", "תשרי"]) ∧
    (suspectDocument true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    ((words.drop 29).take 6 = ["כל", "שטרי", "לא", "ריעי", "הני", "ריעי"]) ∧
    (suspectDocument a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WroteInNisanBorrowedInTishrei
