import VerifiedTalmud.Catalog
/-! 71a:11–12. The flags mark that the father wishes it and that the mother wishes it. Both are needed. The third flag marks a mother fit for the father. Rabbi Yehuda excludes a son whose mother was not, and the Gemara asks what “not fit” means. -/
namespace Talmud.BothParentsMustWish
open Catalog

def paragraph11 : List String := ["מתני׳", "היה", "אביו", "רוצה", "ואמו", "אינה", "רוצה", "אביו", "אינו", "רוצה", "ואמו", "רוצה", "אינו", "נעשה", "בן", "סורר", "ומורה", "עד", "שיהו", "שניהם", "רוצין", "רבי", "יהודה", "אומר", "אם", "לא", "היתה", "אמו", "ראויה", "לאביו", "אינו", "נעשה", "בן", "סורר", "ומורה:"]
def paragraph12 : List String := ["גמ׳", "מאי", "אינה", "ראויה", "אילימא", "חייבי", "כריתות", "וחייבי", "מיתות", "ב\"ד", "סוף", "סוף", "אבוה", "אבוה", "נינהו", "ואמיה", "אמיה", "נינהו"]

def words : List String := paragraph11 ++ paragraph12
abbrev rebelliousSon (fatherWants motherWants : Bool) := fatherWants && motherWants
abbrev rebelliousYehuda (fatherWants motherWants fitting : Bool) := fatherWants && motherWants && fitting

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (f m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 4 = ["עד", "שיהו", "שניהם", "רוצין"]) ∧
    (rebelliousSon f m = true ↔ (f = true ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

theorem consequence (f m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 36).take 3 = ["מאי", "אינה", "ראויה"]) ∧
    (rebelliousYehuda f m false = false ∧ rebelliousYehuda f m true = rebelliousSon f m) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.BothParentsMustWish
