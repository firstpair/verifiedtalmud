import VerifiedTalmud.Catalog
/-! 46b:4–5. The flags mark that the loaves are the primary element and that the loaves were replaced after the waving. Ben Nannas holds the sheep are primary; since the sheep were waved, new loaves need no waving. According to Rabbi Akiva the loaves are primary, so one side says new loaves must be waved; the other says the sheep, which permit them, were already waved. The dilemma stands unresolved (teiku); the theorem models the first side. -/
namespace Talmud.NewLoavesAfterTheWaving
open Catalog

def paragraph4 : List String := ["ואליבא", "דבן", "ננס", "לא", "תיבעי", "לך", "דאמר", "כבשים", "עיקר", "כי", "תיבעי", "לך", "אליבא", "דר\"ע", "דאמר", "לחם", "עיקר", "מאי"]
def paragraph5 : List String := ["כיון", "דלחם", "עיקר", "בעי", "תנופה", "או", "דלמא", "כיון", "דמתירין", "דידיה", "כבשים", "נינהו", "לא", "צריך", "תנופה", "תיקו"]

def words : List String := paragraph4 ++ paragraph5
abbrev mustWave (loavesPrimary newLoaves : Bool) : Bool := loavesPrimary && newLoaves

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 2).take 1 = ["ננס"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 0).take 9 = ["ואליבא", "דבן", "ננס", "לא", "תיבעי", "לך", "דאמר", "כבשים", "עיקר"]) ∧
    (mustWave false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 18).take 5 = ["כיון", "דלחם", "עיקר", "בעי", "תנופה"]) ∧
    (mustWave true true = true ∧ mustWave l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.NewLoavesAfterTheWaving
