import VerifiedTalmud.Catalog
/-! 85b:7–9. When most of it is wormy; Rabbi Yirmeya asks whether a majority of each grain or of the se’a, and Rava whether consecrating it is like a blemished animal; both stand unresolved. The first flag marks the majority. Only moist wood; dry wood is scraped and fit. The second flag marks moisture. -/
namespace Talmud.WormyWheatAndTheConsecratedBlemish
open Catalog

def paragraph7 : List String := ["ואם", "התליעה", "פסולה:", "תנו", "רבנן", "סולת", "שהתליעה", "רובה", "פסולה", "וחיטין", "שהתליעו", "רובן", "פסולות", "בעי", "רבי", "ירמיה", "ברוב", "חטה", "או", "ברוב", "סאה", "תיקו:"]
def paragraph8 : List String := ["בעי", "רבא", "הקדישן", "מהו", "שילקה", "עליהן", "משום", "בעל", "מום", "כיון", "דפסיל", "כבעל", "מום", "דמי", "או", "דלמא", "אין", "בעל", "מום", "אלא", "בבהמה", "תיקו:"]
def paragraph9 : List String := ["תנן", "התם", "כל", "עץ", "שנמצא", "בו", "תולעת", "פסול", "לגבי", "מזבח", "אמר", "שמואל", "לא", "שנו", "אלא", "לח", "אבל", "יבש", "גוררו", "וכשר"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev unfitFlour (majorityWormy : Bool) (fine : Bool) := majorityWormy && fine
abbrev woodUnfit (wormy moist : Bool) := wormy && moist

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 13).take 3 = ["בעי", "רבי", "ירמיה"]) else
  if p = «rava» then decide ((words.drop 22).take 2 = ["בעי", "רבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 54).take 3 = ["אמר", "שמואל", "לא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 5).take 4 = ["סולת", "שהתליעה", "רובה", "פסולה"]) ∧
    (unfitFlour m true = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 56).take 8 = ["לא", "שנו", "אלא", "לח", "אבל", "יבש", "גוררו", "וכשר"]) ∧
    (woodUnfit w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WormyWheatAndTheConsecratedBlemish
