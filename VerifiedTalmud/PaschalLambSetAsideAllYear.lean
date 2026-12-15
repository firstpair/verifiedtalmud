import VerifiedTalmud.Catalog
/-! 41b:11–13. First flag: the offering has a fixed time; second: it may be set aside all year. Rabbi Oshaya says the Paschal lamb counts because it may be designated at any time of the year. The Rabbi Elazar whom Rabbi Yoḥanan cites in the previous line is left unnamed. First flag: the animal is blemished; second: Rabbi Yoḥanan’s view. Rabbi Yannai limits the ruling to unblemished animals, since a blemish is known; Rabbi Yoḥanan extends it, since a blemish may be overlooked. -/
namespace Talmud.PaschalLambSetAsideAllYear
open Catalog

def paragraph11 : List String := ["גמ׳", "השוחט", "לשם", "עולה", "אשם", "תלוי", "בר", "נידר", "ונידב", "הוא", "אמר", "ר'", "יוחנן", "הא", "מני", "רבי", "אלעזר", "היא", "דאמר", "מתנדב", "אדם", "אשם", "תלוי", "בכל", "יום"]
def paragraph12 : List String := ["פסח", "בר", "נידב", "ונידר", "הוא", "זמנא", "קביעא", "ליה", "אמר", "ר'", "אושעיא", "שאני", "פסח", "הואיל", "והפרשתו", "כל", "השנה", "כולה"]
def paragraph13 : List String := ["א\"ר", "ינאי", "לא", "שנו", "אלא", "תמימים", "אבל", "בעלי", "מומין", "מידע", "ידיע", "ור'", "יוחנן", "אמר", "אפי'", "בעלי", "מומין", "נמי", "זימנין", "דרמי", "ליה", "מידי", "אמומא", "ולא", "ידיע:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev vowable (fixedTime setAsideAllYear : Bool) : Bool := !fixedTime || setAsideAllYear
abbrev invalidSlaughter (blemished yochananView : Bool) : Bool := !blemished || yochananView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 3 = ["אמר", "ר'", "יוחנן"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 34).take 2 = ["ר'", "אושעיא"]) else
  if p = «rabbi-yannai» then decide ((words.drop 43).take 2 = ["א\"ר", "ינאי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 36).take 7 = ["שאני", "פסח", "הואיל", "והפרשתו", "כל", "השנה", "כולה"]) ∧
    (vowable true true = true ∧ vowable true false = false ∧ vowable false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 54).take 7 = ["ור'", "יוחנן", "אמר", "אפי'", "בעלי", "מומין", "נמי"]) ∧
    (invalidSlaughter false y = true ∧ invalidSlaughter true false = false ∧ invalidSlaughter true true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.PaschalLambSetAsideAllYear
