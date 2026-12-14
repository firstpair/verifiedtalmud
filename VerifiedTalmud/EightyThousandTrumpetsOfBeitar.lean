import VerifiedTalmud.Catalog
/-! 57a:21–22. The first flag marks a birth, the second a boy. Code 1 is a cedar for a boy, code 2 a cypress for a girl. Rabbi Zeira reports from Rabbi Abbahu in Rabbi Yoḥanan’s name: eighty thousand. -/
namespace Talmud.EightyThousandTrumpetsOfBeitar
open Catalog

def paragraph21 : List String := ["אשקא", "דריספק", "חריב", "ביתר", "דהוו", "נהיגי", "כי", "הוה", "מתיליד", "ינוקא", "שתלי", "ארזא", "ינוקתא", "שתלי", "תורניתא", "וכי", "הוו", "מינסבי", "קייצי", "להו", "ועבדו", "גננא", "יומא", "חד", "הוה", "קא", "חלפא", "ברתיה", "דקיסר", "אתבר", "שקא", "דריספק", "קצו", "ארזא", "ועיילו", "לה", "אתו", "נפול", "עלייהו", "מחונהו", "אתו", "אמרו", "ליה", "לקיסר", "מרדו", "בך", "יהודאי", "אתא", "עלייהו:"]
def paragraph22 : List String := ["(איכה", "ב,", "ג)", "גדע", "בחרי", "אף", "כל", "קרן", "ישראל", "א\"ר", "זירא", "א\"ר", "אבהו", "א\"ר", "יוחנן", "אלו", "שמונים", "[אלף]", "קרני", "מלחמה", "שנכנסו", "לכרך", "ביתר", "בשעה", "שלכדוה", "והרגו", "בה", "אנשים", "ונשים", "וטף", "עד", "שהלך", "דמן", "ונפל", "לים", "הגדול", "שמא", "תאמר", "קרובה", "היתה", "רחוקה", "היתה", "מיל"]

def words : List String := paragraph21 ++ paragraph22
abbrev treeFor (born boy : Bool) : Nat := if !born then 0 else if boy then 1 else 2
abbrev officers (thousands : Nat) : Nat := thousands * 1000

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 58).take 2 = ["א\"ר", "זירא"]) else
  if p = «rabbi-abahu» then decide ((words.drop 60).take 2 = ["א\"ר", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 62).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 6 = ["ינוקא", "שתלי", "ארזא", "ינוקתא", "שתלי", "תורניתא"]) ∧
    (treeFor true true = 1 ∧ treeFor true false = 2 ∧ treeFor false b = 0) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 64).take 5 = ["אלו", "שמונים", "[אלף]", "קרני", "מלחמה"]) ∧
    (officers 80 = 80000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EightyThousandTrumpetsOfBeitar
