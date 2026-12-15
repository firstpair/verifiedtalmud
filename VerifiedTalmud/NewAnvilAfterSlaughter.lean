import VerifiedTalmud.Catalog
/-! 11a:12–15. The flags say the anvil is new and whether there is a risk he will reconsider. Abaye permits even a new anvil for breaking bones, since after slaughter there is no such risk. The first flag says a choice of animal or pot remains, the second that the animal is already slaughtered. One may reconsider about the animal or the pot, but once slaughtered the meat stands to be broken. -/
namespace Talmud.NewAnvilAfterSlaughter
open Catalog

def paragraph12 : List String := ["איכא", "דאמרי", "אמר", "אביי", "לא", "נצרכא", "אלא", "אפילו", "תברא", "גרמי", "חדתי", "מהו", "דתימא", "ממלך", "ולא", "תבר", "עלה", "קמ\"ל"]
def paragraph13 : List String := ["ובית", "שמאי", "לא", "חיישי", "לאמלוכי", "והתניא", "בית", "שמאי", "אומרים", "אין", "מוליכין", "טבח", "וסכין", "אצל", "בהמה", "ולא", "בהמה", "אצל", "טבח", "וסכין", "ובית", "הלל", "אומרים", "מוליכין", "זה", "אצל", "זה"]
def paragraph14 : List String := ["בית", "שמאי", "אומרים", "אין", "מוליכין", "תבלין", "ומדוך", "אצל", "מדוכה", "ולא", "מדוכה", "אצל", "תבלין", "ומדוך", "ובית", "הלל", "אומרים", "מוליכין", "זה", "אצל", "זה"]
def paragraph15 : List String := ["הכי", "השתא", "בשלמא", "בהמה", "אתי", "לאמלוכי", "דאמר", "נשבק", "האי", "בהמה", "כחושה", "ומייתינא", "בהמה", "אחריתי", "דשמינה", "מינה", "קדרה", "נמי", "אתי", "לאימלוכי", "דאמר", "נשבק", "האי", "קדרה", "דבעיא", "תבלין", "ומייתינא", "אחריתי", "דלא", "בעיא", "תבלין", "הכא", "מאי", "איכא", "למימר", "ממלך", "ולא", "תבר", "כיון", "דשחטה", "לתבירא", "קיימא:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
abbrev mayReconsider (choiceRemains alreadySlaughtered : Bool) : Bool := choiceRemains && !alreadySlaughtered
abbrev anvilPermitted (isNew reconsiderRisk : Bool) : Bool := !reconsiderRisk
abbrev teacher : Person := «abaye»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 4 = ["אפילו", "תברא", "גרמי", "חדתי"]) ∧
    (anvilPermitted true (mayReconsider true true) = true ∧ teacher = «abaye») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 101).take 6 = ["ממלך", "ולא", "תבר", "כיון", "דשחטה", "לתבירא"]) ∧
    (mayReconsider c true = false ∧ mayReconsider true false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.NewAnvilAfterSlaughter
