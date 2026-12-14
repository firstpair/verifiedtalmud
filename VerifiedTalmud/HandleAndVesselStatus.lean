import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 126b:1–3. The chain passes through Rav Asi, who is not modeled. The function records the final authority. Count the points on which Rabbi Yoḥanan agrees and disagrees, with one agreement as stated. -/
namespace Talmud.HandleAndVesselStatus
open Catalog

def paragraph1 : List String := ["שיש", "להם", "בית", "אחיזה", "ניטלין", "בשבת", "ואמר", "רב", "יהודה", "בר", "שילא", "אמר", "רב", "אסי", "אמר", "רבי", "יוחנן", "והוא", "שיש", "תורת", "כלי", "עליהן"]
def paragraph2 : List String := ["וכי", "תימא", "הכא", "נמי", "דאיכא", "תורת", "כלי", "עליו", "ומי", "בעי", "רשב\"ג", "תורת", "כלי", "עליו", "והתניא", "חריות", "של", "דקל", "שגדרן", "לשם", "עצים", "ונמלך", "עליהן", "לישיבה", "צריך", "לקשר", "רשב\"ג", "אומר", "אין", "צריך", "לקשר"]
def paragraph3 : List String := ["רבי", "יוחנן", "סבירא", "ליה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev authority (p : Person) : Option Person := if p = «rav-yehudah-b-sheila» then some «rabbi-yochanan-b-napacha» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-sheila» then decide ((words.drop 8).take 3 = ["יהודה", "בר", "שילא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-sheila» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 11 = ["ואמר", "רב", "יהודה", "בר", "שילא", "אמר", "רב", "אסי", "אמר", "רבי", "יוחנן"]) ∧
    (authority «rav-yehudah-b-sheila» = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a d : Nat) :
    (inPassage «rav-yehudah-b-sheila» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 53).take 9 = ["רבי", "יוחנן", "סבירא", "ליה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]) ∧
    (a + d = 2 → a = 1 → d = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HandleAndVesselStatus
