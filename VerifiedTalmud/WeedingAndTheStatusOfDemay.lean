import VerifiedTalmud.Catalog
/-! 9:3:3. In the stated weeding case, doubtful means demay. The flag records only the particular ground of permission offered here. Assume no independent correction of the produce. Growth by itself cannot remove the certain prohibition. -/
namespace Talmud.WeedingAndTheStatusOfDemay
open Catalog

def words : List String := ["תַּנֵּי", "הַמְנַכֵּשׁ", "עִם", "הַכּוּתִי", "מוּתָּר", "בִּדְמַאי.", "הָא", "בְּוַדַּאי", "לֹא.", "לָמָּה.", "שֶׁהַדְּמַאי", "בָטֵל", "בִּמְחוּבָּר", "לְקַרְקַע", "וְאֵין", "גִּידּוּלֵי", "אִיסּוּר", "מַעֲלִין", "אוֹתוֹ."]

inductive Status1838 where | doubtful | certain deriving DecidableEq
abbrev cleared1838 (s : Status1838) (rooted : Bool) := rooted && decide (s = .doubtful)

theorem textualCase (s : Status1838) (r : Bool) :
    ((words.drop 0).take 9 = ["תַּנֵּי", "הַמְנַכֵּשׁ", "עִם", "הַכּוּתִי", "מוּתָּר", "בִּדְמַאי.", "הָא", "בְּוַדַּאי", "לֹא."] ∧
     (words.drop 10).take 4 = ["שֶׁהַדְּמַאי", "בָטֵל", "בִּמְחוּבָּר", "לְקַרְקַע"]) ∧
    (cleared1838 s r = true ↔ s = .doubtful ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 10).take 9 = ["שֶׁהַדְּמַאי", "בָטֵל", "בִּמְחוּבָּר", "לְקַרְקַע", "וְאֵין", "גִּידּוּלֵי", "אִיסּוּר", "מַעֲלִין", "אוֹתוֹ."]) ∧
    (cleared1838 .doubtful r ≠ cleared1838 .certain r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WeedingAndTheStatusOfDemay
