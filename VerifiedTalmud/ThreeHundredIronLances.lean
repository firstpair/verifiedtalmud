import VerifiedTalmud.Catalog
/-! 8b:15. First flag: he was old and could not flee; second: he told the young ordinees to run. He stayed like an unturnable stone. Rabbi Yehuda ben Bava is named only in the English and in the preceding paragraphs. Three hundred (ג׳ מאות) as in both Hebrew and English. -/
namespace Talmud.ThreeHundredIronLances
open Catalog

def words : List String := ["כיון", "שהכירו", "בהם", "אויבים", "אמר", "להם", "בני", "רוצו", "אמרו", "לו", "רבי", "ואתה", "מה", "תהא", "עליך", "אמר", "להם", "הריני", "מוטל", "לפניהם", "כאבן", "שאין", "לה", "הופכין", "אמרו", "לא", "זזו", "משם", "עד", "שנעצו", "לגופו", "ג'", "מאות", "לולניאות", "של", "ברזל", "ועשאוהו", "לגופו", "ככברה"]

abbrev lances : Nat := 300
abbrev stays (old toldToRun : Bool) : Bool := old && toldToRun

theorem textualCase (r : Bool) :
    ((words.drop 17).take 7 = ["הריני", "מוטל", "לפניהם", "כאבן", "שאין", "לה", "הופכין"]) ∧
    (stays true true = true ∧ stays false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (n : Nat) :
    ((words.drop 28).take 8 = ["עד", "שנעצו", "לגופו", "ג'", "מאות", "לולניאות", "של", "ברזל"]) ∧
    (lances = 300 ∧ (lances = 3 * n → n = 100)) := by
  refine ⟨by decide, ?_⟩
  unfold lances
  omega

end Talmud.ThreeHundredIronLances
