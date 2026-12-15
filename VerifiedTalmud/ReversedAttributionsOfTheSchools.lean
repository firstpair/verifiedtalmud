import VerifiedTalmud.Catalog
/-! 9b:9–10. One may not slaughter on a Festival unless earth was prepared before; Beit Shammai let him dig with a spade. The flags mark the Hillel view and prepared earth. The attributions are reversed: where the stated stringency is reversed, the stringent view belongs to the other school. The flags mark reversal and the stated stringency. -/
namespace Talmud.ReversedAttributionsOfTheSchools
open Catalog

def paragraph9 : List String := ["ורמינהי", "השוחט", "חיה", "ועוף", "ביום", "טוב", "ב\"ש", "אומרים", "יחפור", "בדקר", "ויכסה", "וב\"ה", "אומרים", "לא", "ישחוט", "אא\"כ", "היה", "לו", "עפר", "מוכן", "מבעוד", "יום"]
def paragraph10 : List String := ["אמר", "רבי", "יוחנן", "מוחלפת", "השיטה", "ממאי", "דלמא", "עד", "כאן", "לא", "קאמרי", "ב\"ש", "התם", "אלא", "היכא", "דאיכא", "דקר", "נעוץ", "אבל", "היכא", "דליכא", "דקר", "נעוץ", "לא"]

def words : List String := paragraph9 ++ paragraph10
abbrev maySlaughter (hillelView earthReady : Bool) : Bool := !hillelView || earthReady
abbrev stringentSchoolIsShammai (reversed statedStringent : Bool) : Bool := xor reversed statedStringent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 6 = ["היה", "לו", "עפר", "מוכן", "מבעוד", "יום"]) ∧
    (maySlaughter true false = false ∧ maySlaughter false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 2 = ["מוחלפת", "השיטה"]) ∧
    (stringentSchoolIsShammai true true = false ∧ stringentSchoolIsShammai false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReversedAttributionsOfTheSchools
