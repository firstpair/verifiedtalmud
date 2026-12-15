import VerifiedTalmud.Catalog
/-! 51b:20. The teacher is identified through his son Shmuel bar Avin. Compare importing the service distinction with including both daughters. Hold the other criteria in Rabbi Yishmael’s reading fixed. -/
namespace Talmud.TheDaughterOfABlemishedPriest
open Catalog

def words : List String := ["ור'", "ישמעאל", "האי", "בת", "ובת", "מאי", "דריש", "ביה", "מיבעי", "ליה", "לכדתני", "אבוהי", "דשמואל", "בר", "אבין", "לפי", "שמצינו", "שחלק", "הכתוב", "בזכרים", "בין", "תמימים", "לבעלי", "מומין", "יכול", "נחלוק", "בבנותיהן", "ת\"ל", "בת", "ובת"]

abbrev included (extended blemish : Bool) := extended || !blemish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 2 = ["ור'", "ישמעאל"]) else
  if p = «rebbi-samuel-b-abin» then decide ((words.drop 12).take 3 = ["דשמואל", "בר", "אבין"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rebbi-samuel-b-abin» = true ∧
     (words.drop 11).take 4 = ["אבוהי", "דשמואל", "בר", "אבין"] ∧
     (words.drop 20).take 7 = ["בין", "תמימים", "לבעלי", "מומין", "יכול", "נחלוק", "בבנותיהן"]) ∧
    (included false b ≠ included true b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (x y : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rebbi-samuel-b-abin» = true ∧
     (words.drop 27).take 3 = ["ת\"ל", "בת", "ובת"]) ∧
    (included true x = included true y ∧ included true x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.TheDaughterOfABlemishedPriest
