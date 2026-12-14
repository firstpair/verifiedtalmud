import VerifiedTalmud.Catalog
/-! 6a:3–4. Rabbi Yehuda relies on the signs only where an elder or a student is present. Abaye infers that a scholar who is in the town carries its affairs. A single marked stone marks the ground beneath it. With two stones, lime between them decides. -/
namespace Talmud.ScholarInTownAndMarkedStones
open Catalog

def paragraph3 : List String := ["ר'", "יהודה", "אומר", "עד", "שיהא", "שם", "זקן", "או", "תלמיד", "לפי", "שאין", "הכל", "בקיאין", "בדבר", "אמר", "אביי", "שמע", "מינה", "צורבא", "מרבנן", "דאיכא", "במתא", "כל", "מילי", "דמתא", "עליה", "רמיא"]
def paragraph4 : List String := ["אמר", "רב", "יהודה", "מצא", "אבן", "מצויינת", "תחתיה", "טמא", "שתים", "אם", "יש", "סיד", "ביניהן", "ביניהן", "טמא", "ואם", "אין", "סיד", "ביניהן", "ביניהן", "טהור"]

def words : List String := paragraph3 ++ paragraph4
abbrev restsOnHim (scholar inTown : Bool) := scholar && inTown
abbrev impureBetween (twoStones lime : Bool) := twoStones && lime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 4 = ["יהודה", "אומר", "עד", "שיהא"]) else
  if p = «abaye» then decide ((words.drop 14).take 2 = ["אמר", "אביי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 27).take 4 = ["אמר", "רב", "יהודה", "מצא"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 18).take 9 = ["צורבא", "מרבנן", "דאיכא", "במתא", "כל", "מילי", "דמתא", "עליה", "רמיא"]) ∧
    (restsOnHim s t = true ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 36).take 6 = ["אם", "יש", "סיד", "ביניהן", "ביניהן", "טמא"]) ∧
    (impureBetween true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ScholarInTownAndMarkedStones
