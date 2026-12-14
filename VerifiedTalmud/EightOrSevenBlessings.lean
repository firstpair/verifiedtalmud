import VerifiedTalmud.Catalog
/-! 17a:2–3. Beit Shammai require eight blessings and Beit Hillel seven. Number the positions of Shabbat, Israel and the seasons. Israel does not sanctify Shabbat, so Shabbat comes first. Rav Yosef rules like Rabbi with this correction; Ravina is left unnamed. -/
namespace Talmud.EightOrSevenBlessings
open Catalog

def paragraph2 : List String := ["תנו", "רבנן", "יום", "טוב", "שחל", "להיות", "בשבת", "בית", "שמאי", "אומרים", "מתפלל", "שמנה", "[ואומר]", "של", "שבת", "בפני", "עצמה", "ושל", "יו\"ט", "בפני", "עצמה", "וב\"ה", "אומרים", "מתפלל", "שבע", "מתחיל", "בשל", "שבת", "ומסיים", "בשל", "שבת", "ואומר", "קדושת", "היום", "באמצע", "רבי", "אומר", "אף", "חותם", "בה", "מקדש", "השבת", "ישראל", "והזמנים"]
def paragraph3 : List String := ["תני", "תנא", "קמיה", "דרבינא", "מקדש", "ישראל", "והשבת", "והזמנים", "אמר", "ליה", "אטו", "שבת", "ישראל", "מקדשי", "ליה", "והא", "שבת", "מקדשא", "וקיימא", "אלא", "אימא", "מקדש", "השבת", "ישראל", "והזמנים", "אמר", "רב", "יוסף", "הלכה", "כרבי", "וכדתריץ", "רבינא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev validOrder (shabbat israel seasons : Nat) : Bool := decide (shabbat < israel ∧ israel < seasons)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 35).take 2 = ["רבי", "אומר"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 70).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (s h : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 10).take 2 = ["מתפלל", "שמנה"]) ∧
    (s = 8 → h = 7 → s = h + 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 63).take 6 = ["אלא", "אימא", "מקדש", "השבת", "ישראל", "והזמנים"]) ∧
    (validOrder 1 2 3 = true ∧ validOrder 2 1 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EightOrSevenBlessings
