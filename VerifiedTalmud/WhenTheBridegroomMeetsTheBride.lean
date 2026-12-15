import VerifiedTalmud.Catalog
/-! 59b:6–7. The flags mark rain and drops splashing up from the puddles to meet it. Rabbi Abbahu (or a baraita) says: from when the groom goes out to meet the bride. Rav Yehuda gives “We thank You for every drop”; Rabbi Yoḥanan concludes it with the longer nishmat passage, so his formula adds a layer to Rav Yehuda’s. -/
namespace Talmud.WhenTheBridegroomMeetsTheBride
open Catalog

def paragraph6 : List String := ["על", "הגשמים", "כו':", "ועל", "הגשמים", "הטוב", "והמטיב", "מברך", "והא\"ר", "אבהו", "ואמרי", "לה", "במתניתא", "תנא", "מאימתי", "מברכין", "על", "הגשמים", "משיצא", "חתן", "לקראת", "כלה"]
def paragraph7 : List String := ["מאי", "מברכין", "אמר", "רב", "יהודה", "מודים", "אנחנו", "לך", "על", "כל", "טפה", "וטפה", "שהורדת", "לנו", "ורבי", "יוחנן", "מסיים", "בה", "הכי", "אילו", "פינו", "מלא", "שירה", "כים", "וכו'", "אין", "אנו", "מספיקין", "להודות", "לך", "ה'", "אלהינו", "עד", "תשתחוה", "בא\"י", "רוב", "ההודאות"]

def words : List String := paragraph6 ++ paragraph7
abbrev blessRain (rainFell splashesUp : Bool) : Bool := rainFell && splashesUp
abbrev formulaLayers (p : Person) : Nat := if p = «rav-yehudah-b-yechezkel» then 1 else if p = «rabbi-yochanan-b-napacha» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 8).take 2 = ["והא\"ר", "אבהו"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 24).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 36).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 8 = ["מאימתי", "מברכין", "על", "הגשמים", "משיצא", "חתן", "לקראת", "כלה"]) ∧
    (blessRain true s = s ∧ blessRain false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 5 = ["ורבי", "יוחנן", "מסיים", "בה", "הכי"]) ∧
    (formulaLayers «rabbi-yochanan-b-napacha» = formulaLayers «rav-yehudah-b-yechezkel» + 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhenTheBridegroomMeetsTheBride
