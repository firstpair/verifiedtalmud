import VerifiedTalmud.Catalog
/-! 58a:14–15. The first flag says repeating the act can only make the ruling stricter, the second that the question concerns ritual purity. Rabbi Yannai had her repeat the weaving to see whether the warp reached her body, a test that could only render her impure. The ban on repeating applies to a test that would lead to leniency; for stringency one repeats. -/
namespace Talmud.RepeatingTheLoomTestForStringency
open Catalog

def paragraph14 : List String := ["ההיא", "איתתא", "דאשתכח", "לה", "דמא", "במשתיתא", "אתאי", "לקמיה", "דרבי", "ינאי", "אמר", "לה", "תיזיל", "ותיתי"]
def paragraph15 : List String := ["והתניא", "אין", "שונין", "בטהרות", "כי", "אמרינן", "אין", "שונין", "לקולא", "אבל", "לחומרא", "שונין"]

def words : List String := paragraph14 ++ paragraph15
abbrev mayRepeat (stringent purityMatter : Bool) : Bool := !purityMatter || stringent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 8).take 2 = ["דרבי", "ינאי"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 6).take 8 = ["אתאי", "לקמיה", "דרבי", "ינאי", "אמר", "לה", "תיזיל", "ותיתי"]) ∧
    (mayRepeat true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 18).take 8 = ["כי", "אמרינן", "אין", "שונין", "לקולא", "אבל", "לחומרא", "שונין"]) ∧
    (mayRepeat false true = false ∧ mayRepeat s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RepeatingTheLoomTestForStringency
