import VerifiedTalmud.Catalog
/-! 21a:7–8. She observes the days for a male or a female birth; the model counts the days of impurity, seven for a male and fourteen for a female. Rabbi Meir has her observe the stricter of both, fourteen days of impurity; the Rabbis hold that what lacks human form is no offspring, modelled as no days of birth impurity. -/
namespace Talmud.FetusOfAnimalForm
open Catalog

def paragraph7 : List String := ["המפלת", "מין", "בהמה", "חיה", "ועוף", "בין", "טמאין", "בין", "טהורין", "אם", "זכר", "תשב", "לזכר", "ואם", "נקבה", "תשב", "לנקבה"]
def paragraph8 : List String := ["ואם", "אין", "ידוע", "תשב", "לזכר", "ולנקבה", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "כל", "שאין", "בו", "מצורת", "אדם", "אינו", "ולד"]

def words : List String := paragraph7 ++ paragraph8
abbrev daysFor (isMale : Bool) : Nat := if isMale then 7 else 14
abbrev unknownDays (rabbis : Bool) : Nat := if rabbis then 0 else max (daysFor true) (daysFor false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 24).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 8 = ["אם", "זכר", "תשב", "לזכר", "ואם", "נקבה", "תשב", "לנקבה"]) ∧
    (daysFor true = 7 ∧ daysFor false = 14) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 9 = ["ואם", "אין", "ידוע", "תשב", "לזכר", "ולנקבה", "דברי", "רבי", "מאיר"]) ∧
    (unknownDays false = 14 ∧ unknownDays true = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FetusOfAnimalForm
