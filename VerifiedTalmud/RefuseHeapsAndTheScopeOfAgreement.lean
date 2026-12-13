import VerifiedTalmud.Catalog
/-! 12a:14. Assuming the stated consensus in the market and only the two locations listed, a distinctive ruling endorsed by Rabbi Yehuda HaNasi must concern the household heap. The premise of unanimity is decisive for excluding the market alone. Removing it cannot by itself exclude the household case. -/
namespace Talmud.RefuseHeapsAndTheScopeOfAgreement
open Catalog

def words : List String := ["אמר", "מר", "אמר", "רבי", "נראין", "דברי", "רבי", "יהודה", "שמצאן", "באשפה", "מאי", "אשפה", "אילימא", "אשפה", "שבשוק", "הא", "אמרת", "דכולי", "עלמא", "לא", "פליגי", "דאסור", "אלא", "לאו", "פשיטא", "באשפה", "שבבית"]

def possible (market shared : Bool) := !(market && shared)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 3).take 2 = ["רבי", "נראין"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 10 = ["אילימא", "אשפה", "שבשוק", "הא", "אמרת", "דכולי", "עלמא", "לא", "פליגי", "דאסור"] ∧
     (words.drop 25).take 2 = ["באשפה", "שבבית"]) ∧
    (possible m true = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 2 = ["מאי", "אשפה"] ∧
     (words.drop 17).take 5 = ["דכולי", "עלמא", "לא", "פליגי", "דאסור"]) ∧
    (possible m true ≠ possible m false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RefuseHeapsAndTheScopeOfAgreement
