import VerifiedTalmud.Catalog
/-! 3:3:8. Regular identifies the relevant teacher in each school. Some false records the explicit exclusion of others. The conclusion affirms the resident’s case. Leave a visitor open because the last sentence does not expressly settle it. -/
namespace Talmud.TheWatchtowerResidentAndTheSchoolteacher
open Catalog

def words : List String := ["מַהוּ", "שֶׁיִּטְבְּלוּ", "לְבַעַל", "הַבּוּרְגָּנִין.", "מִן", "מַה", "דְּתַנֵּי", "בֵּית", "סֵפֶר", "וּבֵית", "תַּלמוּד", "טוֹבְלִין", "לְסֹפֵר", "וּלְמַשְׁנֶה.", "אֲבָל", "לֹא", "לָאֲחֵרִים.", "הָדָא", "אָמְרָה", "שֶׁהֵן", "טוֹבְלִין", "לְבַעַל", "הַבּוּרְגָּנִין."]

inductive Site1110 where
  | elementary | study | tower
  deriving DecidableEq
open Site1110
def fixed1110 (regular : Bool) : Site1110 → Option Bool
  | elementary | study => some regular
  | tower => if regular then some true else none

theorem textualCase (r : Bool) :
    ((words.drop 7).take 10 = ["בֵּית", "סֵפֶר", "וּבֵית", "תַּלמוּד", "טוֹבְלִין", "לְסֹפֵר", "וּלְמַשְׁנֶה.", "אֲבָל", "לֹא", "לָאֲחֵרִים."]) ∧
    (fixed1110 r elementary = fixed1110 r study ∧ (fixed1110 r study = some true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 17).take 6 = ["הָדָא", "אָמְרָה", "שֶׁהֵן", "טוֹבְלִין", "לְבַעַל", "הַבּוּרְגָּנִין."]) ∧
    (fixed1110 true tower = fixed1110 true study ∧ fixed1110 false tower ≠ fixed1110 false study) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWatchtowerResidentAndTheSchoolteacher
