import VerifiedTalmud.Catalog
/-! 12a:7–10. Assume the described opportunity for seclusion at the meal. This tests only the stated bar in light of Abaye’s local variation. Record prior seclusion, the number of appointed attendants and overnight presence for the examples, without universalizing to all localities. -/
namespace Talmud.LocalVariationInJudeanCustoms
open Catalog

def paragraph7 : List String := ["מתני׳", "האוכל", "אצל", "חמיו", "ביהודה", "שלא", "בעדים", "אינו", "יכול", "לטעון", "טענת", "בתולים", "מפני", "שמתייחד", "עמה:"]
def paragraph8 : List String := ["גמ׳", "מדקתני", "האוכל", "מכלל", "דאיכא", "דוכתא", "ביהודה", "נמי", "דלא", "אכיל", "אמר", "אביי", "ש\"מ", "ביהודה", "נמי", "מקומות", "מקומות", "יש", "כדתניא", "א\"ר", "יהודה", "ביהודה", "בראשונה", "היו", "מייחדין", "את", "החתן", "ואת", "הכלה", "שעה", "אחת", "קודם", "כניסתן", "לחופה", "כדי", "שיהא", "לבו", "גס", "בה", "ובגליל", "לא", "היו", "עושין", "כן"]
def paragraph9 : List String := ["ביהודה", "בראשונה", "היו", "מעמידין", "להם", "שני", "שושבינין", "אחד", "לו", "ואחד", "לה", "כדי", "למשמש", "את", "החתן", "ואת", "הכלה", "בשעת", "כניסתן", "לחופה", "ובגליל", "לא", "היו", "עושין", "כן"]
def paragraph10 : List String := ["ביהודה", "בראשונה", "היו", "שושבינין", "ישנים", "בבית", "שחתן", "וכלה", "ישנים", "בה", "ובגליל", "לא", "היו", "עושין", "כן"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev barsClaim (meal witnessed : Bool) := meal && !witnessed
abbrev practices (judeanExample : Bool) := (judeanExample, if judeanExample then 2 else 0, judeanExample)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 26).take 1 = ["אביי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 34).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem textualCase (m w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 6 = ["האוכל", "אצל", "חמיו", "ביהודה", "שלא", "בעדים"] ∧
     (words.drop 25).take 8 = ["אמר", "אביי", "ש\"מ", "ביהודה", "נמי", "מקומות", "מקומות", "יש"]) ∧
    (barsClaim m w = true ↔ m = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 6 = ["א\"ר", "יהודה", "ביהודה", "בראשונה", "היו", "מייחדין"] ∧
     (words.drop 64).take 6 = ["שני", "שושבינין", "אחד", "לו", "ואחד", "לה"] ∧
     (words.drop 87).take 12 = ["שושבינין", "ישנים", "בבית", "שחתן", "וכלה", "ישנים", "בה", "ובגליל", "לא", "היו", "עושין", "כן"]) ∧
    (practices true = (true,2,true) ∧ practices false = (false,0,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LocalVariationInJudeanCustoms
