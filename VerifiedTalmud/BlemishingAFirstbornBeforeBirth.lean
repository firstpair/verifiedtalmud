import VerifiedTalmud.Catalog
/-! 24b:4–5. The first flag marks a firstborn already born, the second a standing Temple. Before birth, at a time without the Temple, one may blemish it. The flags are as before. The mishna speaks of Temple times; he speaks of today, when it cannot be offered. -/
namespace Talmud.BlemishingAFirstbornBeforeBirth
open Catalog

def paragraph4 : List String := ["גמ׳", "אמר", "רב", "יהודה", "מותר", "להטיל", "מום", "בבכור", "קודם", "שיצא", "לאויר", "העולם", "תנן", "אומר", "אדם", "מה", "שבמעיה", "של", "זו", "עולה", "עולה", "אין", "שלמים", "לא", "[ואת]", "אמרת", "דמצית", "מפקעת", "ליה", "מקדושתה"]
def paragraph5 : List String := ["אמר", "לך", "רב", "יהודה", "ה\"מ", "בזמן", "שבית", "המקדש", "קיים", "כי", "קאמינא", "אנא", "בזמן", "הזה", "דלא", "חזי", "להקרבה"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayBlemish (born templeStands : Bool) : Bool := !born && !templeStands

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 4).take 8 = ["מותר", "להטיל", "מום", "בבכור", "קודם", "שיצא", "לאויר", "העולם"]) ∧
    (mayBlemish false false = true ∧ mayBlemish true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 42).take 5 = ["בזמן", "הזה", "דלא", "חזי", "להקרבה"]) ∧
    (mayBlemish b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BlemishingAFirstbornBeforeBirth
