import VerifiedTalmud.Catalog
/-! 41b:1–2. The flags mark firstborn status and a blemish. Rava asks whether Rabbi Yishmael is certain of the status. Lashes need certainty of firstborn status, which is the practical point of Rava’s question. -/
namespace Talmud.AndrogynousFirstborn
open Catalog

def paragraph1 : List String := ["בעי", "רבא", "מאי", "טעמא", "דרבי", "ישמעאל", "מיפשט", "פשיטא", "ליה", "אנדרוגינוס", "בכור", "הוא", "ומומו", "עמו", "או", "דילמא", "ספוקי", "מספקא", "ליה", "ואם", "תימצא", "לומר", "קאמר", "אם", "תימצא", "לומר", "בכור", "הוא", "הרי", "מומו", "עמו"]
def paragraph2 : List String := ["למאי", "נפקא", "מינה", "למילקא", "עליה", "משום", "גיזה", "ועבודה", "אי", "נמי", "למיתבה", "לכהן"]

def words : List String := paragraph1 ++ paragraph2
abbrev eatenBlemished (firstborn blemish : Bool) := !firstborn || blemish
abbrev lashes (firstborn certain : Bool) := firstborn && certain

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 5).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 5 = ["אנדרוגינוס", "בכור", "הוא", "ומומו", "עמו"]) ∧
    (eatenBlemished f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 34).take 5 = ["למילקא", "עליה", "משום", "גיזה", "ועבודה"]) ∧
    (lashes true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AndrogynousFirstborn
