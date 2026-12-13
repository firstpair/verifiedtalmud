import VerifiedTalmud.Catalog
/-! 85b:16. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.MosesReceivesThresholds
open Catalog

def words : List String := ["וכי", "תימא", "קסבר", "אין", "שחיטה", "לעוף", "מן", "התורה", "ונחירתו", "זו", "היא", "שחיטתו", "והתניא", "רבי", "אומר", "(דברים", "יב,", "כא)", "כאשר", "צויתיך", "מלמד", "שנצטוה", "משה", "על", "הושט", "ועל", "הקנה", "ועל", "רוב", "אחד", "בעוף", "ועל", "רוב", "שנים", "בבהמה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabi» then atWords ["רבי", "אומר"] else
  if p = «moses» then atWords ["משה"] else
  []

theorem premise :
    witness «rabi» = [13] ∧
    witness «moses» = [22] ∧
    atWords ["כאשר", "צויתיך"] = [18] ∧
    atWords ["שנצטוה", "משה", "על", "הושט", "ועל", "הקנה"] = [21] := by decide

theorem analysis :
    witness «rabi» = [13] ∧
    witness «moses» = [22] ∧
    atWords ["ועל", "רוב", "אחד", "בעוף"] = [27] ∧
    atWords ["ועל", "רוב", "שנים", "בבהמה"] = [31] := by decide

end Talmud.MosesReceivesThresholds
