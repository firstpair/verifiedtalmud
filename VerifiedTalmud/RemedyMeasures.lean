import VerifiedTalmud.Catalog
/-! 109b:10. Let h be half a quarter and q a quarter of one common measure l. Three remedies each help for two ailments. -/
namespace Talmud.RemedyMeasures
open Catalog

def words : List String := ["רב", "אויא", "אמר", "רביעתא", "דחלבא", "מעיזא", "חיורתא", "רב", "הונא", "בר", "יהודה", "אמר", "לייתי", "אתרוגא", "חליתא", "ולחייקיה", "ולימלייה", "דובשא", "ולותבה", "בי", "מיללי", "דנורא", "וליכליה", "רבי", "חנינא", "אמר", "מי", "רגלים", "בני", "ארבעים", "יום", "ברזינא", "לזיבורא", "רביעאה", "לעקרבא", "פלגא", "ריבעא", "לגילויא", "ריבעא", "אפילו", "לכשפים", "מעלו", "אמר", "רבי", "יוחנן", "אניגרון", "ואבנגר", "ותירייקה", "מעלו", "בין", "לגילויא", "בין", "לכשפים"]

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-bar-yehuda» then decide ((words.drop 8).take 3 = ["הונא", "בר", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 1 = ["יוחנן"]) else
  false

theorem textualCase (h q l : Nat) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 6 = ["פלגא", "ריבעא", "לגילויא", "ריבעא", "אפילו", "לכשפים"]) ∧
    (8 * h = l → 4 * q = l → q = 2 * h) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Nat) :
    (inPassage «rav-huna-bar-yehuda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 8 = ["אניגרון", "ואבנגר", "ותירייקה", "מעלו", "בין", "לגילויא", "בין", "לכשפים"]) ∧
    (r = 3 → 2 * r = 6) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RemedyMeasures
