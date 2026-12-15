import VerifiedTalmud.Catalog
/-! 117a:21. He said “this difficulty and that difficulty, this resolution and that resolution”: two difficulties and two resolutions, four points in all. The newcomer is Rav Kahana, left unnamed by the project’s convention until the catalog separates the Rav Kahanas. The first flag marks a newcomer from Babylonia, the second that he showed sharpness in the review. Reish Lakish reports that a lion has come up from Babylonia. -/
namespace Talmud.ALionCameUpFromBabylonia
open Catalog

def words : List String := ["אזיל", "אשכחיה", "לריש", "לקיש", "דיתיב", "וקא", "מסיים", "מתיבתא", "דיומא", "לרבנן", "אמר", "להו", "ריש", "לקיש", "היכא", "אמרו", "ליה", "אמאי", "אמר", "להו", "האי", "קושיא", "והאי", "קושיא", "והאי", "פירוקא", "והאי", "פירוקא", "אמרו", "ליה", "לריש", "לקיש", "אזל", "ריש", "לקיש", "א\"ל", "לרבי", "יוחנן", "ארי", "עלה", "מבבל", "לעיין", "מר", "במתיבתא", "דלמחר"]

abbrev points (difficulties resolutions : Nat) : Nat := difficulties + resolutions
abbrev reportsLion (newcomer sharp : Bool) : Bool := newcomer && sharp

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 36).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 8 = ["האי", "קושיא", "והאי", "קושיא", "והאי", "פירוקא", "והאי", "פירוקא"]) ∧
    (d = 2 → points d 2 = 4) := by
  refine ⟨by decide, ?_⟩
  unfold points
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 3 = ["ארי", "עלה", "מבבל"]) ∧
    (reportsLion true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ALionCameUpFromBabylonia
