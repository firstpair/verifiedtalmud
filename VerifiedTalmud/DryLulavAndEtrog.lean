import VerifiedTalmud.Catalog
/-! 31a:12–14. The first flag marks Rabbi Yehuda’s view and the second marks an etrog. The answer derives the binding from the word for branches, in the name of Rabbi Tarfon. -/
namespace Talmud.DryLulavAndEtrog
open Catalog

def paragraph12 : List String := ["תנא", "יבש", "פסול", "רבי", "יהודה", "מכשיר", "אמר", "רבא", "מחלוקת", "בלולב", "דרבנן", "סברי", "מקשינן", "לולב", "לאתרוג", "מה", "אתרוג", "בעי", "הדר", "אף", "לולב", "בעי", "הדר", "ור'", "יהודה", "סבר", "לא", "מקשינן", "לולב", "לאתרוג", "אבל", "באתרוג", "דברי", "הכל", "הדר", "בעינן"]
def paragraph13 : List String := ["ובלולב", "לא", "בעי", "ר'", "יהודה", "הדר", "והתנן", "רבי", "יהודה", "אומר", "יאגדנו", "מלמעלה", "מ\"ט", "לאו", "משום", "דבעי", "הדר"]
def paragraph14 : List String := ["לא", "כדקתני", "טעמא", "רבי", "יהודה", "אומר", "משום", "ר'", "טרפון", "כפות", "תמרים", "כפות", "ואם", "היה", "פרוד", "יכפתנו"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev dryValid (holdsYehuda etrog : Bool) := holdsYehuda && !etrog
abbrev mustBind (beautyRequired spread : Bool) := spread

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 3 = ["רבי", "יהודה", "מכשיר"]) else
  if p = «rava» then decide ((words.drop 6).take 3 = ["אמר", "רבא", "מחלוקת"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 61).take 1 = ["טרפון"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 30).take 6 = ["אבל", "באתרוג", "דברי", "הכל", "הדר", "בעינן"]) ∧
    (dryValid false e = false ∧ (dryValid true e = true ↔ e = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 62).take 7 = ["כפות", "תמרים", "כפות", "ואם", "היה", "פרוד", "יכפתנו"]) ∧
    (mustBind b true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.DryLulavAndEtrog
