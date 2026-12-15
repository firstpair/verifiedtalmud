import VerifiedTalmud.Catalog
/-! 54a:1–3. First flag: an ox fell; second: a donkey fell. The word or, and for Rabbi Yehuda the singular and fall, separate the cases, so either one alone makes him liable. First flag: the victim is a living creature; second: it is one of the explicit details. Only items like the detail are included, so every living creature is covered and an inanimate item is not. -/
namespace Talmud.OxOrDonkeyAndLivingCreatures
open Catalog

def paragraph1 : List String := ["או", "מבעי", "ליה", "לחלק", "ורבי", "יהודה", "לחלק", "מונפל", "נפקא", "ורבנן", "ונפל", "טובא", "משמע"]
def paragraph2 : List String := ["אימא", "ונפל", "כלל", "שור", "וחמור", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "שור", "וחמור", "אין", "מידי", "אחרינא", "לא"]
def paragraph3 : List String := ["אמרי", "בעל", "הבור", "ישלם", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "מה", "הפרט", "מפורש", "בעלי", "חיים", "אף", "כל", "בעלי", "חיים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev liableFor (oxFell donkeyFell : Bool) : Bool := oxFell || donkeyFell
abbrev covered (living explicitDetail : Bool) : Bool := explicitDetail || living

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (o d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 5 = ["ורבי", "יהודה", "לחלק", "מונפל", "נפקא"]) ∧
    (liableFor true d = true ∧ liableFor o true = true ∧ liableFor false false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 47).take 9 = ["מה", "הפרט", "מפורש", "בעלי", "חיים", "אף", "כל", "בעלי", "חיים"]) ∧
    (covered true d = true ∧ covered false false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OxOrDonkeyAndLivingCreatures
