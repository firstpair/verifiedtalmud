import VerifiedTalmud.Catalog
/-! 26a:14–15. The flags select Rabbi Elazar’s rule, say whether the document is a bill of divorce, and whether its standard part was written in advance. Rabbi Yehuda invalidates every prewritten document. Rabbi Elazar, written as an abbreviation, is not linked. He validates them all except bills of divorce, decreeing for the standard part because of the essential part but not for other documents because of bills of divorce. -/
namespace Talmud.PrewrittenFormsOfDocuments
open Catalog

def paragraph14 : List String := ["ר'", "יהודה", "פוסל", "בכולן", "גזר", "טופס", "אטו", "תורף", "גזר", "שטרות", "אטו", "גיטין"]
def paragraph15 : List String := ["ור\"א", "מכשיר", "בכולן", "חוץ", "מגיטי", "נשים", "טופס", "אטו", "תורף", "גזר", "שטרות", "אטו", "גיטין", "לא", "גזר:"]

def words : List String := paragraph14 ++ paragraph15
abbrev valid (elazarRule isGet preWritten : Bool) : Bool := !preWritten || (elazarRule && !isGet)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 4 = ["ר'", "יהודה", "פוסל", "בכולן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 8 = ["ר'", "יהודה", "פוסל", "בכולן", "גזר", "טופס", "אטו", "תורף"]) ∧
    (valid false g true = false ∧ valid false g false = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 5 = ["מכשיר", "בכולן", "חוץ", "מגיטי", "נשים"]) ∧
    (valid true false true = true ∧ valid true true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrewrittenFormsOfDocuments
