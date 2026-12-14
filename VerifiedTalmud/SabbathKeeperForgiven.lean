import VerifiedTalmud.Catalog
/-! 118b:3. The first flag records keeping the Sabbath according to its law, the second idolatry like that of the generation of Enosh. The statement says “even” an idolater. The model therefore ignores that flag. -/
namespace Talmud.SabbathKeeperForgiven
open Catalog

def words : List String := ["אמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "כל", "המשמר", "שבת", "כהלכתו", "אפי'", "עובד", "ע\"ז", "[כדור]", "אנוש", "מוחלין", "לו", "שנאמר", "(ישעיהו", "נו,", "ב)", "אשרי", "אנוש", "יעשה", "זאת", "וגו'", "מחללו", "אל", "תקרי", "מחללו", "אלא", "מחול", "לו"]

abbrev forgiven (keeps _idolatry : Bool) := keeps

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  false

theorem textualCase (k i : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 7).take 4 = ["כל", "המשמר", "שבת", "כהלכתו"]) ∧
    (forgiven k i = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases i <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 28).take 6 = ["אל", "תקרי", "מחללו", "אלא", "מחול", "לו"]) ∧
    (forgiven k true = forgiven k false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.SabbathKeeperForgiven
