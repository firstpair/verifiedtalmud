import VerifiedTalmud.Catalog
/-! 87b:18. Model only consecration through the table. The first component is for offering, the second exposes the item to invalidation. Rav Ḥisda’s answer to Rami bar Ḥama denies the first for a handful regardless of height. Grant the reach in Rabbi Yoḥanan’s account. Under the distinction in the answer, the two effects separate exactly for an item within reach that is unsuitable for the table. -/
namespace Talmud.HandfulsAtTableHeight
open Catalog

def words : List String := ["אמר", "ליה", "אינו", "מקדש", "ליקרב", "אבל", "מקדש", "ליפסל:"]
def context87bp16 : List String := ["בעא", "מיניה", "רמי", "בר", "חמא", "מרב", "חסדא", "שלחן", "מהו", "שיקדש", "קמצים", "בגודש", "שלו", "מדמקדש", "לחם", "קמצים", "נמי", "מקדש", "או", "דלמא", "דחזי", "ליה", "מקדש", "דלא", "חזי", "ליה", "לא", "מקדש"]
def context87bp17 : List String := ["אמר", "ליה", "אינו", "מקדש", "איני", "והאמר", "רבי", "יוחנן", "לדברי", "האומר", "טפחיים", "ומחצה", "קופל", "נמצא", "שלחן", "מקדש", "חמשה", "עשר", "טפח", "למעלה", "לדברי", "האומר", "טפחיים", "קופל", "נמצא", "שלחן", "מקדש", "י\"ב", "טפח", "למעלה"]


def effects (inReach properItem : Bool) := (inReach && properItem, inReach)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((context87bp16.drop 2).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rav-chisda» then decide ((context87bp16.drop 5).take 2 = ["מרב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context87bp17.drop 5).take 3 = ["והאמר", "רבי", "יוחנן"]) else
  false

theorem handful (reached : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 2).take 3 = ["אינו", "מקדש", "ליקרב"]) ∧
    (effects reached false = (false, reached)) := by
  refine ⟨by decide, ?_⟩
  cases reached <;> decide

theorem distinguish (r p : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 3 = ["אבל", "מקדש", "ליפסל:"]) ∧
    ((effects r p).1 ≠ (effects r p).2 ↔ r = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

end Talmud.HandfulsAtTableHeight
