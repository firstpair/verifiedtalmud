import VerifiedTalmud.Catalog
/-! 100b:16–17. First flag: he repeats the act; second: with his wife’s consent. Without her consent he is a sinner. Same flags: Rava’s advice for sons is with her consent, the baraita condemns it without. -/
namespace Talmud.RepeatingWithAndWithoutConsent
open Catalog

def paragraph16 : List String := ["תניא", "נמי", "הכי", "גם", "בלא", "דעת", "נפש", "לא", "טוב", "זה", "הכופה", "אשתו", "לדבר", "מצוה", "ואץ", "ברגלים", "חוטא", "זה", "הבועל", "ושונה"]
def paragraph17 : List String := ["איני", "והאמר", "רבא", "הרוצה", "לעשות", "כל", "בניו", "זכרים", "יבעול", "וישנה", "ל\"ק", "כאן", "לדעת", "כאן", "שלא", "לדעת:"]

def words : List String := paragraph16 ++ paragraph17
abbrev sinner (repeats consent : Bool) : Bool := repeats && !consent
abbrev advised (repeats consent : Bool) : Bool := repeats && consent

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 22).take 1 = ["רבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 6 = ["ואץ", "ברגלים", "חוטא", "זה", "הבועל", "ושונה"]) ∧
    (sinner true false = true ∧ sinner r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 31).take 5 = ["כאן", "לדעת", "כאן", "שלא", "לדעת:"]) ∧
    (advised true true = true ∧ advised r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RepeatingWithAndWithoutConsent
