import VerifiedTalmud.Catalog
/-! 69a:22. Rava’s objection at 69a:19–21 leads to this reading of the baraita. Each pair lists immersions for menstruation and then for ziva. The daytime count continues at 69b:1, which also gives the count for arrival at night. By day she has seven immersions for menstruation. At night the count for menstruation includes that night, giving eight. -/
namespace Talmud.FifteenImmersions
open Catalog

def words : List String := ["אלא", "אימא", "הכי", "ראיתי", "ואיני", "יודע", "כמה", "ראיתי", "אי", "בימי", "נדה", "ראיתי", "או", "בימי", "זיבה", "ראיתי", "מטבילין", "אותה", "ט\"ו", "טבילות", "אתאי", "קמן", "ביממא", "יהבינן", "לה", "שב", "לנדה"]

def context69ap19 : List String := ["לא", "ראיתי", "כל", "עיקר", "מטבילין", "אותה", "ט\"ו", "טבילות", "אמר", "רבא", "האי", "דינא", "דלא", "דינא", "דייני", "בגלחי", "דאית", "ליה", "תורא", "לירעי", "חד", "יומא", "דלית", "ליה", "תורא", "לירעי", "תרי", "יומי"]
abbrev immersions2153 (byDay : Bool) : Nat × Nat := if byDay then (7, 8) else (8, 7)
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context69ap19.drop 8).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 16).take 4 = ["מטבילין", "אותה", "ט\"ו", "טבילות"] ∧
     (words.drop 20).take 7 = ["אתאי", "קמן", "ביממא", "יהבינן", "לה", "שב", "לנדה"]) ∧
    ((immersions2153 true).1 + (immersions2153 true).2 = 15 ∧ (immersions2153 false).1 + (immersions2153 false).2 = 15) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 20).take 7 = ["אתאי", "קמן", "ביממא", "יהבינן", "לה", "שב", "לנדה"]) ∧
    ((immersions2153 d).1 = 7 ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FifteenImmersions
