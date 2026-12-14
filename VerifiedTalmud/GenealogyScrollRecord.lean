import VerifiedTalmud.Catalog
/-! 49b:5–6. Record the entry Shimon ben Azzai reports from the genealogical scroll found in Jerusalem. The entry names one killer and one victim. Abaye’s doubt between Rav and Shmuel in the preceding paragraph is not modeled. -/
namespace Talmud.GenealogyScrollRecord
open Catalog

def paragraph5 : List String := ["ואביי", "שומרת", "יבם", "מספקא", "ליה", "אי", "כרב", "אי", "כשמואל:"]
def paragraph6 : List String := ["א\"ר", "שמעון", "בן", "עזאי", "כו':", "תני", "שמעון", "בן", "עזאי", "אומר", "מצאתי", "מגלת", "יוחסין", "בירושלים", "וכתוב", "בה", "איש", "פלוני", "ממזר", "מאשת", "איש", "וכתוב", "בה", "משנת", "ר'", "אליעזר", "בן", "יעקב", "קב", "ונקי", "וכתוב", "בה", "מנשה", "הרג", "את", "ישעיה"]

def words : List String := paragraph5 ++ paragraph6
abbrev slain (p : Person) : Option Person := if p = «menasseh-(king-of-judah)» then some «isaiah» else none

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["ואביי"]) else
  if p = «rav» then decide ((words.drop 6).take 1 = ["כרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["כשמואל:"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 10).take 3 = ["שמעון", "בן", "עזאי"]) else
  if p = «menasseh-(king-of-judah)» then decide ((words.drop 41).take 1 = ["מנשה"]) else
  if p = «isaiah» then decide ((words.drop 44).take 1 = ["ישעיה"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 41).take 4 = ["מנשה", "הרג", "את", "ישעיה"]) ∧
    (slain «menasseh-(king-of-judah)» = some «isaiah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     inPassage «menasseh-(king-of-judah)» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 19).take 4 = ["מצאתי", "מגלת", "יוחסין", "בירושלים"]) ∧
    (slain «isaiah» = none ∧ slain «menasseh-(king-of-judah)» ≠ slain «isaiah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GenealogyScrollRecord
