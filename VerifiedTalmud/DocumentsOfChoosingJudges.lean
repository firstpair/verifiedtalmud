import VerifiedTalmud.Catalog
/-! 20a:6–7. It is set aside until Elijah comes, unless cancellations among them say what to do. The flags mark knowing its status and a cancellation document. Each litigant chooses one judge and the two choose a third: three judges. -/
namespace Talmud.DocumentsOfChoosingJudges
open Catalog

def paragraph6 : List String := ["מצא", "שטר", "בין", "שטרותיו", "ואינו", "יודע", "מה", "טיבו", "יהא", "מונח", "עד", "שיבא", "אליהו", "אם", "יש", "עמהן", "סמפונות", "יעשה", "מה", "שבסמפונות:"]
def paragraph7 : List String := ["גמ׳", "מאי", "שטרי", "ברורין", "הכא", "תרגמו", "שטרי", "טענתא", "רבי", "ירמיה", "אמר", "זה", "בורר", "לו", "אחד", "וזה", "בורר", "לו", "אחד:"]

def words : List String := paragraph6 ++ paragraph7
abbrev judges (each : Nat) : Nat := each + each + 1
abbrev mayReturn (knows : Bool) (cancels : Bool) := knows || cancels

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 28).take 3 = ["רבי", "ירמיה", "אמר"]) else
  false

theorem textualCase (k c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 8).take 5 = ["יהא", "מונח", "עד", "שיבא", "אליהו"]) ∧
    (mayReturn k c = false ↔ k = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 31).take 7 = ["זה", "בורר", "לו", "אחד", "וזה", "בורר", "לו"]) ∧
    (judges 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DocumentsOfChoosingJudges
