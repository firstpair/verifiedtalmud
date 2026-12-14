import VerifiedTalmud.Catalog
/-! 48a:1–2. The father of twin males owes five sela coins for the firstborn. If one died within thirty days, the survivor may not be the firstborn, so the father is exempt. Flags: the survivor is surely the firstborn, and a twin died within thirty days. Rabbi Yehuda holds that the property was already obligated. The other view, credited by abbreviation to Rabbi Meir, exempts heirs who have divided; he is not linked. Flags: Rabbi Yehuda’s view and a prior division. -/
namespace Talmud.TwinFirstbornsOneDiedWithinThirty
open Catalog

def paragraph1 : List String := ["מתני׳", "מי", "שלא", "בכרה", "אשתו", "וילדה", "שני", "זכרים", "נותן", "ה'", "סלעים", "לכהן", "מת", "אחד", "מהן", "בתוך", "שלשים", "יום", "האב", "פטור"]
def paragraph2 : List String := ["מת", "האב", "והבנים", "קיימים", "ר\"מ", "אומר", "אם", "נתנו", "עד", "שלא", "חלקו", "נתנו", "ואם", "לאו", "פטורין", "ר'", "יהודה", "אומר", "נתחייבו", "נכסים", "זכר", "ונקבה", "אין", "כאן", "לכהן", "כלום:"]

def words : List String := paragraph1 ++ paragraph2
abbrev fatherOwes (survivorSurelyFirstborn oneDiedEarly : Bool) := survivorSurelyFirstborn || !oneDiedEarly
abbrev heirsPay (yehudaView dividedFirst : Bool) := yehudaView || !dividedFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 1 = ["יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 8 = ["מת", "אחד", "מהן", "בתוך", "שלשים", "יום", "האב", "פטור"]) ∧
    (fatherOwes false true = false ∧ fatherOwes s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 38).take 8 = ["נתחייבו", "נכסים", "זכר", "ונקבה", "אין", "כאן", "לכהן", "כלום:"]) ∧
    (heirsPay true d = true ∧ heirsPay false true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TwinFirstbornsOneDiedWithinThirty
