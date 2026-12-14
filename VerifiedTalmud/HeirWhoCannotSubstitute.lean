import VerifiedTalmud.Catalog
/-! 91a:1–3. The mishna follows Rabbi Yehuda, who flogs even for a prohibition involving no action. The first flag is a prohibition without action; the second Rabbi Yehuda’s view. It lets an heir substitute, whereas Rabbi Yehuda says an heir neither substitutes nor places his hands; the tanna agrees with him in one matter and differs in the other. -/
namespace Talmud.HeirWhoCannotSubstitute
open Catalog

def paragraph1 : List String := ["לא", "שאדם", "רשאי", "להמיר", "אלא", "שאם", "המיר", "מומר", "וסופג", "את", "הארבעים", "א\"ל", "הא", "מני", "ר'", "יהודה", "היא", "דאמר", "לאו", "שאין", "בו", "מעשה", "לוקין", "עליו"]
def paragraph2 : List String := ["ומי", "מצית", "מוקמת", "לה", "כר'", "יהודה", "והא", "קתני", "רישא", "הכל", "ממירין", "אחד", "האנשים", "ואחד", "הנשים", "והוינן", "בה", "הכל", "לאתויי", "מאי", "לאתויי", "יורש", "ודלא", "כר'", "יהודה"]
def paragraph3 : List String := ["דאי", "כר\"י", "האמר", "יורש", "אינו", "ממיר", "יורש", "אינו", "סומך", "האי", "תנא", "סבר", "לה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev lashes (noAction yehudaView : Bool) := !noAction || yehudaView
abbrev heirSubstitutes (yehudaView isHeir : Bool) := !isHeir || !yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 3 = ["ר'", "יהודה", "היא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 12 = ["הא", "מני", "ר'", "יהודה", "היא", "דאמר", "לאו", "שאין", "בו", "מעשה", "לוקין", "עליו"]) ∧
    (lashes true y = y ∧ lashes false y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 49).take 9 = ["דאי", "כר\"י", "האמר", "יורש", "אינו", "ממיר", "יורש", "אינו", "סומך"]) ∧
    (heirSubstitutes true h = !h ∧ heirSubstitutes false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HeirWhoCannotSubstitute
