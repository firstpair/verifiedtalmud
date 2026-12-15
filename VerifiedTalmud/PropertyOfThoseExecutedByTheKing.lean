import VerifiedTalmud.Catalog
/-! 48b:8. Their property goes to the king, while the property of those executed by the court goes to the heirs. The first flag is execution by the king; the second Rabbi Yehuda's view. Rabbi Yehuda says that even the property of those executed by the king goes to the heirs; they answer him from Ahab, who went down to take possession of Naboth's vineyard. Rabbi Yehuda is taken to be the Tanna Rabbi Yehuda bar Ilai. -/
namespace Talmud.PropertyOfThoseExecutedByTheKing
open Catalog

def words : List String := ["ת\"ר", "הרוגי", "מלכות", "נכסיהן", "למלך", "הרוגי", "ב\"ד", "נכסיהן", "ליורשין", "ר'", "יהודה", "אומר", "אף", "הרוגי", "מלכות", "נכסיהן", "ליורשין", "אמרו", "ליה", "לרבי", "יהודה", "והלא", "כבר", "נאמר", "(מלכים", "א", "כא,", "יח)", "הנה", "בכרם", "נבות", "אשר", "ירד", "שם", "לרשתו"]

abbrev toKing (executedByKing yehuda : Bool) : Bool := executedByKing && !yehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 2 = ["לרבי", "יהודה"]) else
  if p = «navot» then decide ((words.drop 30).take 1 = ["נבות"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «navot» = true ∧
     (words.drop 1).take 4 = ["הרוגי", "מלכות", "נכסיהן", "למלך"]) ∧
    (toKing true false = true ∧ toKing false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «navot» = true ∧
     (words.drop 12).take 5 = ["אף", "הרוגי", "מלכות", "נכסיהן", "ליורשין"]) ∧
    (toKing k true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PropertyOfThoseExecutedByTheKing
