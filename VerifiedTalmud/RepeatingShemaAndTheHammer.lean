import VerifiedTalmud.Catalog
/-! 25a:12–13. Code 1 is reprehensible and 2 is silenced. Following Rashi, a repeated word is only reprehensible, while a repeated verse is silenced. Rava answers Rav Pappa that one who did not attend is struck until he does; repetition is not excused. -/
namespace Talmud.RepeatingShemaAndTheHammer
open Catalog

def paragraph12 : List String := ["מיתיבי", "הקורא", "את", "שמע", "וכופלה", "הרי", "זה", "מגונה", "מגונה", "הוא", "דהוי", "שתוקי", "לא", "משתקינן", "ליה", "לא", "קשיא", "הא", "דאמר", "מילתא", "מילתא", "ותני", "לה", "הא", "דאמר", "פסוקא", "פסוקא", "ותני", "לה"]
def paragraph13 : List String := ["א\"ל", "רב", "פפא", "לרבא", "ודלמא", "מעיקרא", "לא", "כיון", "דעתיה", "והשתא", "כיון", "דעתיה", "אמר", "ליה", "חברותא", "כלפי", "שמיא", "אי", "לא", "מכוין", "דעתיה", "מחינא", "ליה", "בארזפתא", "דנפחא", "עד", "דמכוין", "דעתיה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev response (wordByWord verseByVerse : Bool) : Nat := if verseByVerse then 2 else if wordByWord then 1 else 0
abbrev excused (unfocusedAtFirst repeats : Bool) := !repeats && !unfocusedAtFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 30).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 32).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 1).take 7 = ["הקורא", "את", "שמע", "וכופלה", "הרי", "זה", "מגונה"]) ∧
    (response true false = 1 ∧ response false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 8 = ["ודלמא", "מעיקרא", "לא", "כיון", "דעתיה", "והשתא", "כיון", "דעתיה"]) ∧
    (excused u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.RepeatingShemaAndTheHammer
