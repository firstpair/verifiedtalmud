import VerifiedTalmud.Catalog
/-! 2b:1–3. The question is put to Rabbi as redactor of the Mishnah. A true flag marks Shabbat, which is severe and will not be treated lightly. -/
namespace Talmud.AnonymousRulingsShabbatAndFestival
open Catalog

def paragraph1 : List String := ["גבי", "יום", "טוב", "דסתם", "לן", "תנא", "כרבי", "יהודה", "דתנן", "אין", "מבקעין", "עצים", "מן", "הקורות", "ולא", "מן", "הקורה", "שנשברה", "ביום", "טוב", "מוקים", "לה", "לבית", "הלל", "כרבי", "יהודה"]
def paragraph2 : List String := ["מכדי", "מאן", "סתמיה", "למתני'", "רבי", "מאי", "שנא", "בשבת", "דסתם", "לן", "כרבי", "שמעון", "ומאי", "שנא", "ביו\"ט", "דסתם", "לן", "כרבי", "יהודה"]
def paragraph3 : List String := ["אמרי", "שבת", "דחמירא", "ולא", "אתי", "לזלזולי", "בה", "סתם", "לן", "כרבי", "שמעון", "דמיקל", "יום", "טוב", "דקיל", "ואתי", "לזלזולי", "ביה", "סתם", "לן", "כרבי", "יהודה", "דמחמיר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev follows (festival : Bool) : Person := if festival then «rabbi-yehudah-b-ilai» else «shimon-bar-yochai»
abbrev strictRuling (severeDay : Bool) := !severeDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 3 = ["כרבי", "יהודה", "דתנן"]) else
  if p = «rabi» then decide ((words.drop 30).take 3 = ["רבי", "מאי", "שנא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 36).take 2 = ["כרבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 33).take 7 = ["בשבת", "דסתם", "לן", "כרבי", "שמעון", "ומאי", "שנא"]) ∧
    (follows true = «rabbi-yehudah-b-ilai» ∧ follows false = «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabi» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 57).take 11 = ["יום", "טוב", "דקיל", "ואתי", "לזלזולי", "ביה", "סתם", "לן", "כרבי", "יהודה", "דמחמיר"]) ∧
    (strictRuling s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AnonymousRulingsShabbatAndFestival
