import VerifiedTalmud.Catalog
/-! 11b:6–7. The flags record an artisan, carrying in the manner of his craft, and Rabbi Yehuda’s view. Rabbi Meir, cited by abbreviation, exempts. Others are exempt even if they carry the same object. -/
namespace Talmud.TailorsNeedleAndTheArtisan
open Catalog

def paragraph6 : List String := ["ת\"ש", "לא", "יצא", "החייט", "במחטו", "התחובה", "לו", "בבגדו", "מאי", "לאו", "בערב", "שבת", "לא", "כי", "תניא", "ההיא", "בשבת", "והתניא", "לא", "יצא", "החייט", "במחטו", "התחובה", "בבגדו", "בע\"ש", "עם", "חשיכה", "הא", "מני", "רבי", "יהודה", "היא", "דאמר", "אומן", "דרך", "אומנתו", "חייב"]
def paragraph7 : List String := ["דתניא", "לא", "יצא", "החייט", "במחטו", "התחובה", "לו", "בבגדו", "ולא", "נגר", "בקיסם", "שבאזנו", "ולא", "סורק", "במשיחה", "שבאזנו", "ולא", "גרדי", "באירא", "שבאזנו", "ולא", "צבע", "בדוגמא", "שבצוארו", "ולא", "שולחני", "בדינר", "שבאזנו", "ואם", "יצא", "פטור", "אבל", "אסור", "דברי", "ר\"מ", "ר'", "יהודה", "אומר", "אומן", "דרך", "אומנתו", "חייב", "ושאר", "כל", "אדם", "פטור"]

def words : List String := paragraph6 ++ paragraph7
abbrev liable (artisan craftWay yehudaView : Bool) := yehudaView && artisan && craftWay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 73).take 7 = ["יהודה", "אומר", "אומן", "דרך", "אומנתו", "חייב", "ושאר"]) else
  false

theorem textualCase (a c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 27).take 5 = ["הא", "מני", "רבי", "יהודה", "היא"]) ∧
    (liable a c true = (a && c) ∧ liable a c false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

theorem consequence (c y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 79).take 4 = ["ושאר", "כל", "אדם", "פטור"]) ∧
    (liable false c y = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases y <;> decide

end Talmud.TailorsNeedleAndTheArtisan
