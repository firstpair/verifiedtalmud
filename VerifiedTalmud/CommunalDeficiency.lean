import VerifiedTalmud.Catalog
/-! 9b:8–9. The flag marks a defect treated like a blemish. Rav Adda bar Ahavah, who draws the inference, has unresolved namesakes and is not modeled. Rav Yosef bar Shemaya, who raises the point to Rav Pappa, has no catalog entry. His objection is that the omer offering is communal and is still disputed. -/
namespace Talmud.CommunalDeficiency
open Catalog

def paragraph8 : List String := ["ואמאי", "שתק", "לימא", "ליה", "צבור", "שאני", "הואיל", "ואישתרי", "טומאה", "לגבייהו", "אישתרי", "נמי", "חסרות", "אמר", "רב", "אדא", "בר", "אהבה", "זאת", "אומרת", "החסרון", "כבעל", "מום", "דמי", "ואין", "בעל", "מום", "בצבור:"]
def paragraph9 : List String := ["יתיב", "רב", "פפא", "וקאמר", "להא", "שמעתא", "א\"ל", "רב", "יוסף", "בר", "שמעיה", "לרב", "פפא", "מי", "לא", "עסקינן", "דרבי", "יוחנן", "וריש", "לקיש", "במנחת", "העומר", "דציבור", "היא", "ופליגי"]

def words : List String := paragraph8 ++ paragraph9
abbrev allowedCommunal (blemishLike : Bool) := !blemishLike
abbrev disputeCovers (_communal : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 29).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 45).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 46).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 20).take 8 = ["החסרון", "כבעל", "מום", "דמי", "ואין", "בעל", "מום", "בצבור:"]) ∧
    (allowedCommunal b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 48).take 5 = ["במנחת", "העומר", "דציבור", "היא", "ופליגי"]) ∧
    (disputeCovers c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CommunalDeficiency
