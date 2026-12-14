import VerifiedTalmud.Catalog
/-! 86b:7–8. Take the counts as stated in the story of Rav Huna son of Rav Natan. The exception for being told to leave is printed in parentheses after the quoted rule. The model follows that reading and says so. -/
namespace Talmud.GuestCupAndHost
open Catalog

def paragraph7 : List String := ["רב", "הונא", "בריה", "דרב", "נתן", "איקלע", "לבי", "רב", "נחמן", "בר", "יצחק", "אמרו", "ליה", "מה", "שמך", "אמר", "להו", "רב", "הונא", "אמרו", "ניתיב", "מר", "אפוריא", "יתיב", "יהבו", "ליה", "כסא", "קבליה", "בחד", "זימנא", "ושתייה", "בתרי", "זימני", "ולא", "אהדר", "אפיה"]
def paragraph8 : List String := ["אמרו", "ליה", "מ\"ט", "קרית", "לך", "רב", "הונא", "אמר", "להו", "בעל", "השם", "אני", "מ\"ט", "כי", "אמרו", "לך", "ניתיב", "אפוריא", "יתבת", "אמר", "להו", "כל", "מה", "שיאמר", "לך", "בעל", "הבית", "עשה", "(חוץ", "מצא)"]

def words : List String := paragraph7 ++ paragraph8
abbrev obeys (asked leave : Bool) := asked && !leave

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 0).take 5 = ["רב", "הונא", "בריה", "דרב", "נתן"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 8).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (t d : Nat) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 27).take 6 = ["קבליה", "בחד", "זימנא", "ושתייה", "בתרי", "זימני"]) ∧
    (t = 1 → d = 2 → d - t = 1 ∧ d = 2*t) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l : Bool) :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 57).take 7 = ["כל", "מה", "שיאמר", "לך", "בעל", "הבית", "עשה"]) ∧
    (obeys true l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.GuestCupAndHost
