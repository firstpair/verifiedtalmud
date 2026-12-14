import VerifiedTalmud.Catalog
/-! 100a:7–8. The flags mark that the forbidden matter gave it taste and that the other pieces are of its kind. This is the view of Rabbi Yehuda, on which the question to Abaye rests. -/
namespace Talmud.PieceBecomesCarcass
open Catalog

def paragraph7 : List String := ["אוקי", "רב", "אמורא", "עליה", "ודרש", "כיון", "שנתן", "טעם", "בחתיכה", "חתיכה", "עצמה", "נעשת", "נבלה", "ואוסרת", "כל", "החתיכות", "כולן", "מפני", "שהן", "מינה"]
def paragraph8 : List String := ["אמר", "ליה", "רב", "ספרא", "לאביי", "מכדי", "רב", "כמאן", "אמרה", "לשמעתיה", "כרבי", "יהודה", "דאמר", "מין", "במינו", "לא", "בטיל", "מאי", "איריא", "כי", "נתן", "טעם", "אפילו", "כי", "לא", "נתן", "טעם", "נמי", "אמר", "ליה", "הכא", "במאי", "עסקינן", "בשקדם", "וסלקו"]

def words : List String := paragraph7 ++ paragraph8
abbrev forbidsAll (gaveTaste sameKind : Bool) := gaveTaste && sameKind
abbrev nullified (sameKind : Bool) := !sameKind

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אוקי", "רב"]) else
  if p = «rav-safra» then decide ((words.drop 23).take 1 = ["ספרא"]) else
  if p = «abaye» then decide ((words.drop 24).take 1 = ["לאביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 4 = ["חתיכה", "עצמה", "נעשת", "נבלה"]) ∧
    (forbidsAll t true = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-safra» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 4 = ["מין", "במינו", "לא", "בטיל"]) ∧
    (nullified s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PieceBecomesCarcass
