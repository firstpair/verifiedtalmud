import VerifiedTalmud.Catalog
/-! 14a:3. The flags mark the young newly ordained and the elderly teacher; he tells them to run while he stays like a stone that cannot be overturned. They did not leave until they had driven three hundred iron spears into him. The teacher, Rabbi Yehuda ben Bava in the English, is not named in this Hebrew paragraph. -/
namespace Talmud.ThreeHundredIronSpears
open Catalog

def words : List String := ["כיון", "שהכירו", "אויביהם", "בהן", "אמר", "להן", "בניי", "רוצו", "אמרו", "לו", "רבי", "מה", "תהא", "עליך", "אמר", "להן", "הריני", "מוטל", "לפניהם", "כאבן", "שאין", "לה", "הופכים", "אמרו", "לא", "זזו", "משם", "עד", "שנעצו", "בו", "שלש", "מאות", "לונביאות", "של", "ברזל", "ועשאוהו", "ככברה"]

abbrev spears : Nat := 300
abbrev shouldRun (young elderly : Bool) : Bool := young && !elderly

theorem textualCase  :
    ((words.drop 6).take 2 = ["בניי", "רוצו"]) ∧
    (shouldRun true false = true ∧ shouldRun false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 5 = ["שלש", "מאות", "לונביאות", "של", "ברזל"]) ∧
    (spears = 300) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeHundredIronSpears
