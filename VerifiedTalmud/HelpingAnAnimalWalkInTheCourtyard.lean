import VerifiedTalmud.Catalog
/-! 128b:10–11. Exclude the special hen case and distinguish supported walking from lifting. The two locations are courtyard and public domain. Compare the exceptional hen with the general animal case, holding the courtyard fixed. -/
namespace Talmud.HelpingAnAnimalWalkInTheCourtyard
open Catalog

def paragraph10 : List String := ["תני", "חדא", "מדדין", "בהמה", "וחיה", "ועוף", "בחצר", "אבל", "לא", "ברה\"ר", "והאשה", "מדדה", "את", "בנה", "ברה\"ר", "ואצ\"ל", "בחצר", "ותניא", "אידך", "אין", "עוקרין", "בהמה", "וחיה", "ועוף", "בחצר", "אבל", "דוחין", "בהן", "שיכנסו"]
def paragraph11 : List String := ["הא", "גופא", "קשיא", "אמרת", "אין", "עוקרין", "אבל", "דדויי", "מדדינן", "הדר", "אמרת", "דוחין", "אין", "מדדין", "לא", "אמר", "אביי", "סיפא", "אתאן", "לתרנגולת"]

def words : List String := paragraph10 ++ paragraph11
abbrev guide (courtyard hen : Bool) := courtyard && !hen
abbrev pushIn (courtyard : Bool) := courtyard

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 45).take 1 = ["אביי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 8 = ["מדדין", "בהמה", "וחיה", "ועוף", "בחצר", "אבל", "לא", "ברה\"ר"] ∧
     (words.drop 19).take 6 = ["אין", "עוקרין", "בהמה", "וחיה", "ועוף", "בחצר"]) ∧
    (guide c false = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 40).take 4 = ["דוחין", "אין", "מדדין", "לא"] ∧
     (words.drop 44).take 5 = ["אמר", "אביי", "סיפא", "אתאן", "לתרנגולת"]) ∧
    (pushIn true ≠ guide true h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HelpingAnAnimalWalkInTheCourtyard
