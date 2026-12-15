import VerifiedTalmud.Catalog
/-! 74b:14–16. Rabbi Yannai’s proposal meets the objection that the marks are distinguishable. Reish Lakish’s meets the distinction between standing and walking. The order follows the text. It would require reading the mishna in accordance with Rabbi Eliezer. He supplies the underlying view and is distinct from the three proposing sages. -/
namespace Talmud.ThreeRejectedExplanationsOfTheMixture
open Catalog

def paragraph14 : List String := ["כולהו", "כרבי", "ינאי", "לא", "אמרי", "בין", "נקובת", "הקוץ", "לדרוסת", "הזאב", "מידע", "ידיע", "האי", "משיך", "והאי", "עגיל"]
def paragraph15 : List String := ["כריש", "לקיש", "לא", "אמרי", "קסברי", "עמדה", "אינה", "צריכה", "מעת", "לעת", "הלכה", "אינה", "צריכה", "בדיקה"]
def paragraph16 : List String := ["כר'", "ירמיה", "לא", "אמרי", "כרבי", "אליעזר", "לא", "מוקמי:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev proposals : List Person := [«rabbi-yannai»,«rabbi-shimon-b-lakish»,«rabbi-yirmeyah»]
abbrev associatedView : Person := «rabbi-eliezer-b-hyrcanus»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 1).take 2 = ["כרבי", "ינאי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 2 = ["כריש", "לקיש"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 30).take 2 = ["כר'", "ירמיה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 34).take 2 = ["כרבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 5 = ["כולהו", "כרבי", "ינאי", "לא", "אמרי"] ∧
     (words.drop 16).take 4 = ["כריש", "לקיש", "לא", "אמרי"]) ∧
    (proposals.take 2 = [«rabbi-yannai»,«rabbi-shimon-b-lakish»] ∧ proposals.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 30).take 8 = ["כר'", "ירמיה", "לא", "אמרי", "כרבי", "אליעזר", "לא", "מוקמי:"]) ∧
    (proposals.getLast? = some «rabbi-yirmeyah» ∧ associatedView ∉ proposals) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeRejectedExplanationsOfTheMixture
