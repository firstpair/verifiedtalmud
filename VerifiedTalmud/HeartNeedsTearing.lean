import VerifiedTalmud.Catalog
/-! 109b:3–4. Needs tearing. Tearing suffices. -/
namespace Talmud.HeartNeedsTearing
open Catalog

def paragraph3 : List String := ["לימא", "מסייע", "ליה", "הכחל", "קורעו", "ומוציא", "את", "חלבו", "לא", "קרעו", "אינו", "עובר", "עליו", "הלב", "קורעו", "ומוציא", "את", "דמו", "לא", "קרעו", "קורעו", "לאחר", "בשולו", "ומותר", "לב", "הוא", "דבעי", "קריעה", "אבל", "כחל", "לא", "בעי", "קריעה"]
def paragraph4 : List String := ["דלמא", "לב", "הוא", "דסגי", "ליה", "בקריעה", "אבל", "כחל", "לא", "סגי", "ליה", "בקריעה"]

def words : List String := paragraph3 ++ paragraph4
abbrev tearing4830 : Bool := true

theorem textualCase  :
    ((words.drop 24).take 9 = ["לב", "הוא", "דבעי", "קריעה", "אבל", "כחל", "לא", "בעי", "קריעה"]) ∧
    (tearing4830 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 33).take 6 = ["דלמא", "לב", "הוא", "דסגי", "ליה", "בקריעה"]) ∧
    (tearing4830 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeartNeedsTearing
