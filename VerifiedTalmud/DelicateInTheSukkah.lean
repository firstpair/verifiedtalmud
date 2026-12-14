import VerifiedTalmud.Catalog
/-! 29a:3–4. The first flag marks rain heavy enough to spoil a dish of pounded grain. The others mark a delicate person and a present discomfort. Because he was delicate, the discomfort counted for him like the spoiling of the dish. -/
namespace Talmud.DelicateInTheSukkah
open Catalog

def paragraph3 : List String := ["ירדו", "גשמים:", "תנא", "משתסרח", "המקפה", "של", "גריסין"]
def paragraph4 : List String := ["אביי", "הוה", "קא", "יתיב", "קמיה", "דרב", "יוסף", "במטללתא", "נשב", "זיקא", "וקא", "מייתי", "ציבותא", "אמר", "להו", "רב", "יוסף", "פנו", "לי", "מאני", "מהכא", "אמר", "ליה", "אביי", "והא", "תנן", "משתסרח", "המקפה", "אמר", "ליה", "לדידי", "כיון", "דאנינא", "דעתאי", "כמי", "שתסרח", "המקפה", "דמי", "לי"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayLeave (porridgeSpoils delicate discomfort : Bool) := porridgeSpoils || (delicate && discomfort)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 7).take 7 = ["אביי", "הוה", "קא", "יתיב", "קמיה", "דרב", "יוסף"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 20).take 4 = ["אמר", "להו", "רב", "יוסף"]) else
  false

theorem textualCase (d c : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 4 = ["משתסרח", "המקפה", "של", "גריסין"]) ∧
    (mayLeave true d c = true ∧ mayLeave false false c = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 38).take 8 = ["כיון", "דאנינא", "דעתאי", "כמי", "שתסרח", "המקפה", "דמי", "לי"]) ∧
    (mayLeave false true true = true ∧ mayLeave false true false = false ∧ mayLeave p true true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DelicateInTheSukkah
