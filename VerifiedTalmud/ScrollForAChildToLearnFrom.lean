import VerifiedTalmud.Catalog
/-! 60a:12–13. The flags say the text is a partial Torah passage, that it is written intermittently (only the opening letters of verses), and that the writer intends to complete the Torah. The tablet was written intermittently, so it is permitted whatever his intention. One may not write a partial scroll for a child to learn from, but if the writer intends to complete it, it is permitted; Rabbi Yehuda then names the portions a child may have. -/
namespace Talmud.ScrollForAChildToLearnFrom
open Catalog

def paragraph12 : List String := ["איתיביה", "כשהוא", "כותב", "רואה", "בטבלא", "וכותב", "מה", "שכתוב", "בטבלא", "מה", "הוא", "כתוב", "בטבלא", "(במדבר", "ה,", "יט)", "אם", "שכב", "אם", "לא", "שכב", "הכא", "במאי", "עסקינן", "בסירוגין"]
def paragraph13 : List String := ["כתנאי", "אין", "כותבין", "מגילה", "לתינוק", "להתלמד", "בה", "ואם", "דעתו", "להשלים", "מותר", "ר'", "יהודה", "אומר", "בבראשית", "עד", "דור", "המבול", "בתורת", "כהנים", "עד", "ויהי", "ביום", "השמיני"]

def words : List String := paragraph12 ++ paragraph13
abbrev permittedText (portion intermittent intendsComplete : Bool) : Bool := !portion || intermittent || intendsComplete

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 36).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 4 = ["הכא", "במאי", "עסקינן", "בסירוגין"]) ∧
    (permittedText true true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 4 = ["ואם", "דעתו", "להשלים", "מותר"]) ∧
    (permittedText true false false = false ∧ permittedText true false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScrollForAChildToLearnFrom
