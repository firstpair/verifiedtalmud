import VerifiedTalmud.Catalog
/-! 63b:6. The aligned reading identifies Rabbi Eliezer. Assume each candidate satisfies its own verse. Compare whether it also satisfies the other. The test leaves ties open. When one candidate preserves both and the other fails, reversing the comparison cannot make the rejected candidate strictly preferable. -/
namespace Talmud.EliezerAndTheReadingThatPreservesBothVerses
open Catalog

def words : List String := ["ר\"א", "אומר", "יכול", "יגישנה", "למערבה", "של", "קרן", "או", "לדרומה", "של", "קרן", "אמרת", "כל", "מקום", "שאתה", "מוצא", "שני", "מקראות", "אחד", "מקיים", "עצמו", "ומקיים", "חבירו", "ואחד", "מקיים", "עצמו", "ומבטל", "חבירו", "מניחין", "זה", "שמקיים", "עצמו", "ומבטל", "חבירו", "ותופשין", "את", "שמקיים", "עצמו", "ומקיים", "חבירו"]

abbrev preserves1440 (own other : Bool) := own && other
abbrev prefer1440 (a b c d : Bool) := preserves1440 a b && !(preserves1440 c d)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 1 = ["ר\"א"]) else
  false

theorem textualCase (b d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 18).take 10 = ["אחד", "מקיים", "עצמו", "ומקיים", "חבירו", "ואחד", "מקיים", "עצמו", "ומבטל", "חבירו"]) ∧
    (prefer1440 true b true d = true ↔ b = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (a b c d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 28).take 12 = ["מניחין", "זה", "שמקיים", "עצמו", "ומבטל", "חבירו", "ותופשין", "את", "שמקיים", "עצמו", "ומקיים", "חבירו"]) ∧
    (prefer1440 a b c d = true → prefer1440 c d a b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

end Talmud.EliezerAndTheReadingThatPreservesBothVerses
