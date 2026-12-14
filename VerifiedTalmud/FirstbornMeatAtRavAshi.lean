import VerifiedTalmud.Catalog
/-! 8b:9–10. The second flag marks the appearance of a priest who helps at the threshing floor. The second flag marks that the hosts named the priest who sold it. -/
namespace Talmud.FirstbornMeatAtRavAshi
open Catalog

def paragraph9 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "יהושע", "היינו", "טעמא", "דישראל", "אסור", "מפני", "שנראה", "ככהן", "המסייע", "בבית", "הגרנות"]
def paragraph10 : List String := ["מר", "זוטרא", "איקלע", "לבי", "רב", "אשי", "אמרו", "ליה", "לטעום", "מר", "מידי", "אייתו", "לקמיה", "בישרא", "א\"ל", "ליכול", "מר", "דמיברי", "משום", "דבוכרא", "הוא", "מנא", "לכו", "הא", "אמרו", "ליה", "דזבן", "לן", "פלוני", "כהן"]

def words : List String := paragraph9 ++ paragraph10
abbrev prohibited (israelite seemsToAssist : Bool) := israelite && seemsToAssist
abbrev questioned (firstborn sellerNamed : Bool) := firstborn && !sellerNamed

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 1).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «mar-zutra» then decide ((words.drop 16).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 20).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (i a : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 6 = ["מפני", "שנראה", "ככהן", "המסייע", "בבית", "הגרנות"]) ∧
    (prohibited i a = true ↔ i = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 42).take 4 = ["דזבן", "לן", "פלוני", "כהן"]) ∧
    (questioned true s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FirstbornMeatAtRavAshi
