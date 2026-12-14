import VerifiedTalmud.Catalog
/-! 19a:12. The first flag marks a document of trust, written before any loan, the second that it is kept at home. The rule is Rav Kahana’s, who is left unlinked. Let not injustice dwell in your tents; Rav Ashi uses the rule to explain why the witnesses are not believed. -/
namespace Talmud.TrustDocumentInTheHouse
open Catalog

def words : List String := ["רב", "אשי", "אמר", "לעולם", "דקאמרי", "עדים", "ודאין", "כתב", "ידם", "יוצא", "ממקום", "אחר", "ודקאמרת", "אמאי", "לא", "מהימני", "כדרב", "כהנא", "דא\"ר", "כהנא", "אסור", "לו", "לאדם", "שישהה", "שטר", "אמנה", "בתוך", "ביתו", "משום", "שנאמר", "(איוב", "יא,", "יד)", "אל", "תשכן", "באהליך", "עולה"]

abbrev forbiddenToKeep (trustDocument inHouse : Bool) := trustDocument && inHouse

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["רב", "אשי", "אמר", "לעולם"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 20).take 8 = ["אסור", "לו", "לאדם", "שישהה", "שטר", "אמנה", "בתוך", "ביתו"]) ∧
    (forbiddenToKeep false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 33).take 4 = ["אל", "תשכן", "באהליך", "עולה"]) ∧
    (forbiddenToKeep true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TrustDocumentInTheHouse
