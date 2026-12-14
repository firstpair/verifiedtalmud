import VerifiedTalmud.Catalog
/-! 89b:3–4. The first flag selects Rabbi Meir’s rule, the second says she still holds a marriage contract. For Rabbi Meir a man may not stay with his wife even an hour without one, so she cannot sell it to him. The first flag says she sold him the marriage contract, the second that she injured him. Rabbi Meir’s concern is that divorce should not be easy for him; with both facts he could divorce her and collect for the injury, so the concern applies. -/
namespace Talmud.NoHourWithoutAMarriageContract
open Catalog

def paragraph3 : List String := ["הא", "ודאי", "ר\"מ", "היא", "דאמר", "אסור", "לאדם", "שישהא", "את", "אשתו", "אפילו", "שעה", "אחת", "בלא", "כתובה"]
def paragraph4 : List String := ["וטעמא", "מאי", "כדי", "שלא", "תהא", "קלה", "בעיניו", "להוציאה", "הכא", "מגרש", "לה", "וגבי", "ליה", "בחבליה", "מינה", "אי", "הכי", "השתא", "נמי", "מגרש", "לה", "וגבי", "ליה", "בחבליה", "מינה"]

def words : List String := paragraph3 ++ paragraph4
abbrev mayStayWith (meirRule hasKetubah : Bool) := !meirRule || hasKetubah
abbrev divorceProfits (soldKetubah injuredHim : Bool) := soldKetubah && injuredHim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 3 = ["ודאי", "ר\"מ", "היא"]) else
  false

theorem textualCase (m k : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 10 = ["אסור", "לאדם", "שישהא", "את", "אשתו", "אפילו", "שעה", "אחת", "בלא", "כתובה"]) ∧
    (mayStayWith m k = false ↔ m = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases k <;> decide

theorem consequence (s i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 17).take 6 = ["כדי", "שלא", "תהא", "קלה", "בעיניו", "להוציאה"]) ∧
    (divorceProfits s i = true ↔ s = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.NoHourWithoutAMarriageContract
