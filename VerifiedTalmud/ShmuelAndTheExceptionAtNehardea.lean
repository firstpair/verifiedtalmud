import VerifiedTalmud.Catalog
/-! 25a:21–23. Compare the two general answers on the hypothesis that the reported exceptional case is exempted. A negative result in the exception alone does not identify a general view. Require different outcomes under one general answer. Concern in the first case alone identifies the broader answer and locates the exception in the second. This models the report only. -/
namespace Talmud.ShmuelAndTheExceptionAtNehardea
open Catalog

def paragraph21 : List String := ["א\"ל", "רב", "חנינא", "בר", "שלמיא", "לרב", "הא", "רבי", "הא", "ר'", "ישמעאל", "בר'", "יוסי", "והא", "רבי", "אושעיא", "והא", "רבי", "יהושע", "בן", "לוי", "מר", "כמאן", "ס\"ל"]
def paragraph22 : List String := ["א\"ל", "אני", "אומר", "אחד", "זה", "ואחד", "זה", "אינה", "חוששת"]
def paragraph23 : List String := ["ושמואל", "אמר", "אחד", "זה", "ואחד", "זה", "חוששת", "ואזדא", "שמואל", "לטעמיה", "דכי", "אתא", "רב", "דימי", "אמר", "מעולם", "לא", "דכו", "שפיר", "בנהרדעא", "לבר", "מההוא", "שפירא", "דאתא", "לקמיה", "דשמואל", "דמנח", "עליה", "חוט", "השערה", "מהאי", "גיסא", "וחזיא", "מהאי", "גיסא", "אמר", "אם", "איתא", "דולד", "הואי", "לא", "הוה", "זיג", "כולי", "האי"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
def concern (both exception : Bool) := both && !exception

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["לרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 33).take 1 = ["ושמואל"]) else
  if p = «rav-dimi» then decide ((words.drop 45).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 27).take 6 = ["אחד", "זה", "ואחד", "זה", "אינה", "חוששת"] ∧
     (words.drop 35).take 5 = ["אחד", "זה", "ואחד", "זה", "חוששת"] ∧
     (words.drop 53).take 3 = ["לבר", "מההוא", "שפירא"]) ∧
    (concern true e = concern false e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (b a c : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 48).take 5 = ["מעולם", "לא", "דכו", "שפיר", "בנהרדעא"] ∧
     (words.drop 63).take 5 = ["מהאי", "גיסא", "וחזיא", "מהאי", "גיסא"]) ∧
    ((concern b a = true ∧ concern b c = false) ↔ b = true ∧ a = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> cases c <;> decide

end Talmud.ShmuelAndTheExceptionAtNehardea
