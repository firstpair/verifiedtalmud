import VerifiedTalmud.Catalog
/-! 22b:5–6. A true flag means the great man present was Rabbi himself. This states the difficulty raised against identifying the man as Rabbi Yaakov bar Aḥa. The second flag is the mourner’s rank. -/
namespace Talmud.BaringShoulderForNasi
open Catalog

def paragraph5 : List String := ["בשלמא", "למ\"ד", "גדול", "הדור", "שעמו", "רבי", "היינו", "דנמנע", "ולא", "חלץ"]
def paragraph6 : List String := ["אלא", "למ\"ד", "רבי", "יעקב", "בר", "אחא", "אמאי", "נמנע", "ולא", "חלץ", "רשב\"ג", "נשיא", "הוה", "וכולי", "עלמא", "מיחייבי", "למיחלץ", "קשיא"]

def words : List String := paragraph5 ++ paragraph6
abbrev refrains (peer : Bool) := peer
abbrev obliged (deceasedNasi _rank : Bool) := deceasedNasi

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 2 = ["שעמו", "רבי"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 13).take 3 = ["יעקב", "בר", "אחא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 2).take 8 = ["גדול", "הדור", "שעמו", "רבי", "היינו", "דנמנע", "ולא", "חלץ"]) ∧
    (refrains p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     (words.drop 21).take 6 = ["נשיא", "הוה", "וכולי", "עלמא", "מיחייבי", "למיחלץ"]) ∧
    (obliged true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BaringShoulderForNasi
