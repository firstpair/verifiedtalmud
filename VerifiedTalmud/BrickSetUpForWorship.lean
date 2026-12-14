import VerifiedTalmud.Catalog
/-! 53b:6–7. The flags record that the Jew set it up in order to bow to it and that the gentile bowed. A person does not forbid what is not his. Rabbi Elazar, who gives the source, is abbreviated in the text and is not linked. -/
namespace Talmud.BrickSetUpForWorship
open Catalog

def paragraph6 : List String := ["ולמה", "לי", "למיתלייה", "במלחמת", "יהושע", "מלתא", "אגב", "אורחא", "קמ\"ל", "כי", "הא", "דאמר", "רב", "יהודה", "אמר", "רב", "ישראל", "שזקף", "לבינה", "להשתחות", "לה", "ובא", "עובד", "כוכבים", "והשתחוה", "לה", "אסרה"]
def paragraph7 : List String := ["מנלן", "דאסרה", "א\"ר", "אלעזר", "כתחילה", "של", "א\"י", "דאמר", "רחמנא", "(דברים", "יב,", "ג)", "ואשריהם", "תשרפון", "באש", "מכדי", "ירושה", "היא", "להם", "מאבותיהם", "ואין", "אדם", "אוסר", "דבר", "שאינו", "שלו"]

def words : List String := paragraph6 ++ paragraph7
abbrev forbidden (ownerShowedIntent gentileBowed : Bool) := ownerShowedIntent && gentileBowed

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 5 = ["דאמר", "רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 14).take 3 = ["אמר", "רב", "ישראל"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 11 = ["ישראל", "שזקף", "לבינה", "להשתחות", "לה", "ובא", "עובד", "כוכבים", "והשתחוה", "לה", "אסרה"]) ∧
    (forbidden s b = true ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 47).take 6 = ["ואין", "אדם", "אוסר", "דבר", "שאינו", "שלו"]) ∧
    (forbidden false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BrickSetUpForWorship
