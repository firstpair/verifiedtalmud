import VerifiedTalmud.Catalog
/-! 19b:9–11. Whether extending the double posts to the size of upright boards counts; Rabba cites “provided he increases with the boards”. Flags: the reading means extending, the wording has the bet. If adding boards were meant, the mishna should say “increases the boards”, without the bet. -/
namespace Talmud.ExtendedDoublePostsOrMoreBoards
open Catalog

def paragraph9 : List String := ["ארי\"ך", "יות\"ר", "בת\"ל", "חיצ\"ת", "חצ\"ר", "שיבש\"ה", "סימן:", "בעא", "מיניה", "אביי", "מרבה", "האריך", "בדיומדין", "כשיעור", "פשוטין", "לר\"מ", "מהו"]
def paragraph10 : List String := ["א\"ל", "תניתוה", "ובלבד", "שירבה", "בפסין", "מאי", "לאו", "דמאריך", "בדיומדין", "לא", "דמפיש", "ועביד", "פשוטין"]
def paragraph11 : List String := ["א\"ה", "האי", "ובלבד", "שירבה", "בפסין", "עד", "שירבה", "פסין", "מיבעי", "ליה", "תני", "עד", "שירבה", "פסין"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev wordingFits (meansExtend withBet : Bool) : Bool := meansExtend == withBet

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 9).take 1 = ["אביי"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 10).take 1 = ["מרבה"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 6 = ["בעא", "מיניה", "אביי", "מרבה", "האריך", "בדיומדין"]) ∧
    (wordingFits true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 35).take 5 = ["עד", "שירבה", "פסין", "מיבעי", "ליה"]) ∧
    (wordingFits false false = true ∧ wordingFits false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExtendedDoublePostsOrMoreBoards
