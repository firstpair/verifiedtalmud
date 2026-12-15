import VerifiedTalmud.Catalog
/-! 35b:11–13. In the case of a later nonviable birth he regards the earlier ḥalitza as effective, itself accounting for the bar to marrying a priest. A rabbinic stringency supplies the bar even without effective ḥalitza. The observed disqualification alone cannot settle effectiveness. -/
namespace Talmud.DisqualificationWithoutEffectiveHalitza
open Catalog

def paragraph11 : List String := ["ואיבעית", "אימא", "קרא", "רבי", "יוחנן", "סבר", "(דברים", "כה,", "ה)", "ובן", "אין", "לו", "אמר", "רחמנא", "והא", "לית", "ליה", "ור\"ל", "סבר", "ובן", "אין", "לו", "עיין", "עליו"]
def paragraph12 : List String := ["איתיביה", "ר'", "יוחנן", "לר\"ל", "אין", "הולד", "של", "קיימא", "הוא", "אסור", "בקרובותיה", "והיא", "אסורה", "בקרוביו", "ופסלה", "מן", "הכהונה", "בשלמא", "לדידי", "דאמינא", "חליצת", "מעוברת", "שמה", "חליצה", "משום", "הכי", "פסלה", "אלא", "לדידך", "דאמרת", "חליצת", "מעוברת", "לא", "שמה", "חליצה", "אמאי", "פסלה", "מן", "הכהונה"]
def paragraph13 : List String := ["א\"ל", "מדרבנן", "ולחומרא", "בעלמא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev barred (effective decree : Bool) := effective || decree

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 1 = ["ור\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 44).take 7 = ["חליצת", "מעוברת", "שמה", "חליצה", "משום", "הכי", "פסלה"]) ∧
    (barred true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 63).take 4 = ["א\"ל", "מדרבנן", "ולחומרא", "בעלמא"]) ∧
    (barred false true = barred true false ∧ barred e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DisqualificationWithoutEffectiveHalitza
