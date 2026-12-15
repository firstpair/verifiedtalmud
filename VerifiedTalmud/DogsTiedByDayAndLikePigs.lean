import VerifiedTalmud.Catalog
/-! 83a:4–5. The first flag says the town is near the border, the second that it is night. There one ties the dog by day and releases it at night; elsewhere it stays tied. Rabbi Eliezer the Great (ben Hyrcanus) equates raising dogs with raising pigs: either one falls under the curse. -/
namespace Talmud.DogsTiedByDayAndLikePigs
open Catalog

def paragraph4 : List String := ["לא", "יגדל", "אדם", "את", "הכלב", "אא\"כ", "קשור", "בשלשלאות", "כו':", "תנו", "רבנן", "לא", "יגדל", "אדם", "את", "הכלב", "אלא", "אם", "כן", "קשור", "בשלשלת", "אבל", "מגדל", "הוא", "בעיר", "הסמוכה", "לספר", "וקושרו", "ביום", "ומתירו", "בלילה"]
def paragraph5 : List String := ["תניא", "רבי", "אליעזר", "הגדול", "אומר", "המגדל", "כלבים", "כמגדל", "חזירים", "למאי", "נפקא", "מינה", "למיקם", "עליה", "בארור"]

def words : List String := paragraph4 ++ paragraph5
abbrev mayBeLoose (borderTown night : Bool) : Bool := borderTown && night
abbrev cursed (dogs pigs : Bool) : Bool := dogs || pigs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 32).take 3 = ["רבי", "אליעזר", "הגדול"]) else
  false

theorem textualCase (b n : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 27).take 4 = ["וקושרו", "ביום", "ומתירו", "בלילה"]) ∧
    (mayBeLoose b n = true ↔ b = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 36).take 4 = ["המגדל", "כלבים", "כמגדל", "חזירים"]) ∧
    (cursed true false = true ∧ cursed false true = true ∧ cursed false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DogsTiedByDayAndLikePigs
