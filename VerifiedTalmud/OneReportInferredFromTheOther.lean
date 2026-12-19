import VerifiedTalmud.Catalog
/-! 20a:18. Rabbi Elazar and Rabbi Yoḥanan describe the force of partitions. An expositor could explain the Sages’ position without accepting it, whereas liability for throwing under the stated conditions involves its application. The final line derives one report from the other. Under the distinction just raised, the applied ruling implies recognition of the partition principle. The reverse inference needs another premise. -/
namespace Talmud.OneReportInferredFromTheOther
open Catalog

def words : List String := ["ולימא", "הא", "ולא", "בעי", "הך", "חדא", "מכלל", "חבירתה", "איתמר:"]

def context20ap15 : List String := ["ומאי", "קמ\"ל", "דלא", "אתו", "רבים", "ומבטלי", "מחיצתא", "הא", "א\"ר", "אלעזר", "חדא", "זימנא"]
def context20ap16 : List String := ["דתנן", "רבי", "יהודה", "אומר", "אם", "היתה", "דרך", "רה\"ר", "מפסקתן", "יסלקנה", "לצדדין", "וחכ\"א", "אינו", "צריך", "רבי", "יוחנן", "ור\"א", "דאמרי", "תרווייהו", "כאן", "הודיעך", "כחן", "של", "מחיצות"]
def context20ap13 : List String := ["לא", "צריכא", "דעבד", "כעין", "פסי", "ביראות", "ברה\"ר", "וזרק", "לתוכה", "חייב"]
def context20ap17 : List String := ["אי", "מהתם", "הוה", "אמינא", "כאן", "ולא", "סבירא", "ליה", "קא", "משמע", "לן", "כאן", "וסבירא", "ליה"]
def explains (reports agrees : Bool) := reports || agrees
def rules (accepts passage : Bool) := accepts && passage
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context20ap15.drop 8).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context20ap16.drop 14).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (reported agrees : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["ולימא", "הא", "ולא", "בעי", "הך"]) ∧
    (((context20ap13.drop 3).take 7 = ["כעין", "פסי", "ביראות", "ברה\"ר", "וזרק", "לתוכה", "חייב"] ∧ (context20ap16.drop 19).take 5 = ["כאן", "הודיעך", "כחן", "של", "מחיצות"] ∧ (context20ap17.drop 4).take 4 = ["כאן", "ולא", "סבירא", "ליה"]) ∧ ((explains reported agrees = true ∧ rules agrees true = false) ↔ reported = true ∧ agrees = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases reported <;> cases agrees <;> decide

theorem consequence (accept traffic report : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 4 = ["חדא", "מכלל", "חבירתה", "איתמר:"]) ∧
    (((context20ap13.drop 3).take 7 = ["כעין", "פסי", "ביראות", "ברה\"ר", "וזרק", "לתוכה", "חייב"] ∧ (context20ap16.drop 19).take 5 = ["כאן", "הודיעך", "כחן", "של", "מחיצות"] ∧ (context20ap17.drop 4).take 4 = ["כאן", "ולא", "סבירא", "ליה"]) ∧ ((rules accept traffic = true → explains report accept = true) ∧ (explains true false ≠ rules false traffic))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases accept <;> cases traffic <;> cases report <;> decide

end Talmud.OneReportInferredFromTheOther
