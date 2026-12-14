import VerifiedTalmud.Catalog
/-! 10b:5–6. The flags record whether the place he left and the place he reached are fasting. The second flag marks appearing before others, such as Esau and Ishmael. -/
namespace Talmud.FastAfterTroublePassed
open Catalog

def paragraph5 : List String := ["ת\"ר", "מי", "שהיה", "מתענה", "על", "הצרה", "ועברה", "על", "החולה", "ונתרפא", "הרי", "זה", "מתענה", "ומשלים", "ההולך", "ממקום", "שאין", "מתענין", "למקום", "שמתענין", "הרי", "זה", "מתענה", "עמהן", "ממקום", "שמתענין", "למקום", "שאין", "מתענין", "הרי", "זה", "מתענה", "ומשלים"]
def paragraph6 : List String := ["שכח", "ואכל", "ושתה", "אל", "יתראה", "בפני", "הצבור", "ואל", "ינהיג", "עידונין", "בעצמו", "שנאמר", "(בראשית", "מב,", "א)", "ויאמר", "יעקב", "לבניו", "למה", "תתראו", "אמר", "להם", "יעקב", "לבניו", "אל", "תראו", "עצמכם", "כשאתם", "שבעין", "לא", "בפני", "עשו", "ולא", "בפני", "ישמעאל", "כדי", "שלא", "יתקנאו", "בכם"]

def words : List String := paragraph5 ++ paragraph6
abbrev mustFast (originFasts destinationFasts : Bool) := originFasts || destinationFasts
abbrev mayAppear (sated beforeOthers : Bool) := !(sated && beforeOthers)

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 49).take 3 = ["יעקב", "לבניו", "למה"]) else
  if p = «esau» then decide ((words.drop 64).take 1 = ["עשו"]) else
  if p = «ishmael» then decide ((words.drop 67).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (o d : Bool) :
    (inPassage «jacob» = true ∧
     inPassage «esau» = true ∧
     inPassage «ishmael» = true ∧
     (words.drop 24).take 9 = ["ממקום", "שמתענין", "למקום", "שאין", "מתענין", "הרי", "זה", "מתענה", "ומשלים"]) ∧
    (mustFast o d = false ↔ (o = false ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «jacob» = true ∧
     inPassage «esau» = true ∧
     inPassage «ishmael» = true ∧
     (words.drop 57).take 5 = ["אל", "תראו", "עצמכם", "כשאתם", "שבעין"]) ∧
    (mayAppear true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FastAfterTroublePassed
