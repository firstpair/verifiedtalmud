import VerifiedTalmud.Catalog
/-! 93a:12. It does not say “burned” but “toasted”. The two false prophets have no catalog entries of their own (catalog ahab and zedekiah are the kings), so they are not named. The flags mark the verb “toasted” and fire. The king made them like toasted grain, roasted on all sides; without fire there is no roasting. -/
namespace Talmud.ToastedNotBurned
open Catalog

def words : List String := ["(ירמיהו", "כט,", "כא)", "כה", "אמר", "ה'", "צבאות", "אלהי", "ישראל", "אל", "אחאב", "בן", "קוליה", "ואל", "צדקיה", "בן", "מעשיה", "הנבאים", "לכם", "בשמי", "לשקר", "וגו'", "וכתיב", "(ירמיהו", "כט,", "כב)", "ולוקח", "מהם", "קללה", "לכל", "גלות", "יהודה", "אשר", "בבבל", "לאמר", "ישימך", "ה'", "כצדקיהו", "וכאחאב", "אשר", "קלם", "מלך", "בבל", "באש", "אשר", "שרפם", "לא", "נאמר", "אלא", "אשר", "קלם", "אמר", "רבי", "יוחנן", "משום", "ר'", "שמעון", "בן", "יוחי", "מלמד", "שעשאן", "כקליות"]

abbrev toastedAllSides (verbToast fire : Bool) : Bool := verbToast && fire

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 51).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 56).take 3 = ["שמעון", "בן", "יוחי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 44).take 7 = ["אשר", "שרפם", "לא", "נאמר", "אלא", "אשר", "קלם"]) ∧
    (toastedAllSides true true = true ∧ toastedAllSides false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 59).take 3 = ["מלמד", "שעשאן", "כקליות"]) ∧
    (toastedAllSides true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToastedNotBurned
