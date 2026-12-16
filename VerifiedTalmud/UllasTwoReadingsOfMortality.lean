import VerifiedTalmud.Catalog
/-! 68a:15. Treat the first prophecy as excluding eventual death and the second as affirming it. One unqualified truth value cannot satisfy both. The first reading concerns Israel and the second other peoples. The final citation explains their presence in the same future setting. -/
namespace Talmud.UllasTwoReadingsOfMortality
open Catalog

def words : List String := ["עולא", "רמי", "כתיב", "(ישעיהו", "כה,", "ח)", "בלע", "המות", "לנצח", "וכתיב", "(ישעיהו", "סה,", "כ)", "כי", "הנער", "בן", "מאה", "שנה", "ימות", "לא", "קשיא", "כאן", "בישראל", "כאן", "בעכו\"ם", "ועובדי", "כוכבים", "מאי", "בעו", "התם", "דכתיב", "(ישעיהו", "סא,", "ה)", "ועמדו", "זרים", "ורעו", "צאנכם", "ובני", "נכר", "אכריכם", "וכורמיכם"]

abbrev eventual148 (israel : Bool) := !israel

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 1 = ["עולא"]) else
  if p = «isaiah» then decide ((words.drop 3).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 0).take 2 = ["עולא", "רמי"] ∧
     (words.drop 6).take 3 = ["בלע", "המות", "לנצח"] ∧
     (words.drop 13).take 6 = ["כי", "הנער", "בן", "מאה", "שנה", "ימות"]) ∧
    (¬ ∃ dies : Bool, dies = false ∧ dies = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 19).take 6 = ["לא", "קשיא", "כאן", "בישראל", "כאן", "בעכו\"ם"] ∧
     (words.drop 34).take 4 = ["ועמדו", "זרים", "ורעו", "צאנכם"]) ∧
    (eventual148 true = false ∧ eventual148 false = true ∧ eventual148 p ≠ eventual148 (!p)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.UllasTwoReadingsOfMortality
