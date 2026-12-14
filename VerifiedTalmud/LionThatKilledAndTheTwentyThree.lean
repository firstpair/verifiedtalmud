import VerifiedTalmud.Catalog
/-! 15b:7–8. The first flag marks an animal that killed; the second selects Reish Lakish rather than Rabbi Yoḥanan. The abbreviation ר"ל is read as Reish Lakish, as the Gemara’s dispute with Rabbi Yoḥanan shows. For Rabbi Yoḥanan he gains the hide; for Reish Lakish the animal has killed and is forbidden, so he gains only merit in Heaven. -/
namespace Talmud.LionThatKilledAndTheTwentyThree
open Catalog

def paragraph7 : List String := ["הארי", "והזאב", "כו':", "אמר", "ר\"ל", "והוא", "שהמיתו", "אבל", "לא", "המיתו", "לא", "אלמא", "קסבר", "יש", "להן", "תרבות", "ויש", "להן", "בעלים", "רבי", "יוחנן", "אמר", "אע\"פ", "שלא", "המיתו", "אלמא", "קסבר", "אין", "להם", "תרבות", "ואין", "להם", "בעלים"]
def paragraph8 : List String := ["תנן", "רבי", "אליעזר", "אומר", "כל", "הקודם", "להורגן", "זכה", "בשלמא", "לר'", "יוחנן", "למאי", "זכה", "זכה", "לעורן", "אלא", "לר\"ל", "למאי", "זכה", "כיון", "שהמיתו", "שוינהו", "רבנן", "כמאן", "דגמר", "דינייהו", "ואיסורי", "הנאה", "נינהו"]

def words : List String := paragraph7 ++ paragraph8
abbrev needs23 (killed lakishView : Bool) : Bool := killed || !lakishView
abbrev meritsHide (lakishView : Bool) (killedAPerson : Bool) : Bool := !(lakishView && killedAPerson)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 1 = ["ר\"ל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 1 = ["יוחנן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 35).take 1 = ["אליעזר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 6 = ["והוא", "שהמיתו", "אבל", "לא", "המיתו", "לא"]) ∧
    (needs23 k true = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 37).take 4 = ["כל", "הקודם", "להורגן", "זכה"]) ∧
    (meritsHide l true = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LionThatKilledAndTheTwentyThree
