import VerifiedTalmud.Catalog
/-! 37b:1–3. The flags record the creditor’s declaration of release and the debtor’s reply that he pays nevertheless. The creditor declared release and the debtor took the money and left without the required reply. -/
namespace Talmud.ReleaseAndAcceptance
open Catalog

def paragraph1 : List String := ["המחזיר", "חוב", "לחבירו", "בשביעית", "צריך", "שיאמר", "לו", "משמט", "אני", "ואם", "אמר", "לו", "אע\"פ", "כן", "יקבל", "הימנו", "שנאמר", "(דברים", "טו,", "ב)", "וזה", "דבר", "השמטה"]
def paragraph2 : List String := ["אמר", "רבה", "ותלי", "לי'", "עד", "דאמר", "הכי", "איתיביה", "אביי", "כשהוא", "נותן", "לו", "אל", "יאמר", "לו", "בחובי", "אני", "נותן", "לך", "אלא", "יאמר", "לו", "שלי", "הן", "ובמתנה", "אני", "נותן", "לך", "אמר", "ליה", "תלי", "ליה", "נמי", "עד", "דאמר", "הכי"]
def paragraph3 : List String := ["אבא", "בר", "מרתא", "דהוא", "אבא", "בר", "מניומי", "הוה", "מסיק", "ביה", "רבה", "זוזי", "אייתינהו", "ניהליה", "בשביעית", "אמר", "ליה", "משמט", "אני", "שקלינהו", "ואזל", "אתא", "אביי", "אשכחיה", "דהוה", "עציב", "אמר", "ליה", "אמאי", "עציב", "מר", "אמר", "ליה", "הכי", "הוה", "מעשה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mayAccept (creditorDeclares debtorInsists : Bool) := creditorDeclares && debtorInsists

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 24).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 31).take 1 = ["אביי"]) else
  if p = «abba-b-marta» then decide ((words.drop 59).take 3 = ["אבא", "בר", "מרתא"]) else
  false

theorem textualCase (c d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «abba-b-marta» = true ∧
     (words.drop 4).take 12 = ["צריך", "שיאמר", "לו", "משמט", "אני", "ואם", "אמר", "לו", "אע\"פ", "כן", "יקבל", "הימנו"]) ∧
    (mayAccept c d = true ↔ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «abba-b-marta» = true ∧
     (words.drop 74).take 6 = ["אמר", "ליה", "משמט", "אני", "שקלינהו", "ואזל"]) ∧
    (mayAccept true d = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ReleaseAndAcceptance
