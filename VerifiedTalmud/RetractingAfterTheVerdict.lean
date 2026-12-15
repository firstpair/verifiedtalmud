import VerifiedTalmud.Catalog
/-! 24b:7–8. Before the verdict, where Rabbi Meir lets him retract and the Rabbis do not; after it, all agree he cannot. The first flag marks a stage after the verdict, the second Rabbi Meir’s view. Rabbi Yoḥanan puts the dispute after the verdict; perhaps before it all agree that one may retract. The model encodes that first side. -/
namespace Talmud.RetractingAfterTheVerdict
open Catalog

def paragraph7 : List String := ["אמר", "ריש", "לקיש", "מחלוקת", "לפני", "גמר", "דין", "אבל", "לאחר", "גמר", "דין", "דברי", "הכל", "אין", "יכול", "לחזור", "בו", "ור'", "יוחנן", "אמר", "לאחר", "גמר", "דין", "מחלוקת"]
def paragraph8 : List String := ["איבעיא", "להו", "לאחר", "גמר", "דין", "מחלוקת", "אבל", "לפני", "גמר", "דין", "דברי", "הכל", "יכול", "לחזור", "בו", "או", "דילמא", "בין", "בזו", "ובין", "בזו", "מחלוקת"]

def words : List String := paragraph7 ++ paragraph8
abbrev retractLakish (afterVerdict meirView : Bool) : Bool := !afterVerdict && meirView
abbrev retractYohananFirst (afterVerdict meirView : Bool) : Bool := !afterVerdict || meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 2 = ["יוחנן", "אמר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 10 = ["אבל", "לאחר", "גמר", "דין", "דברי", "הכל", "אין", "יכול", "לחזור", "בו"]) ∧
    (retractLakish true m = false ∧ retractLakish false true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 9 = ["אבל", "לפני", "גמר", "דין", "דברי", "הכל", "יכול", "לחזור", "בו"]) ∧
    (retractYohananFirst false m = true ∧ retractYohananFirst true false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RetractingAfterTheVerdict
