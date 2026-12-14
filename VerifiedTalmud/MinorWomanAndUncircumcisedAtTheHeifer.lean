import VerifiedTalmud.Catalog
/-! 3a:14–15. The first flag selects Rabbi Yehuda’s view, the others mark a minor and a woman. The Rabbis exclude the minor and so include the woman; Rabbi Yehuda includes the minor and excludes the woman. The first flag marks an uncircumcised sprinkler, the second Rabbi Elazar’s rule, which “everyone is fit to sprinkle” is read to include. -/
namespace Talmud.MinorWomanAndUncircumcisedAtTheHeifer
open Catalog

def paragraph14 : List String := ["הכל", "כשרין", "לקדש", "לאתויי", "מאי", "לרבי", "יהודה", "לאתויי", "קטן", "ולרבנן", "לאתויי", "אשה", "דתנן", "הכל", "כשרין", "לקדש", "חוץ", "מחרש", "שוטה", "וקטן", "רבי", "יהודה", "מכשיר", "בקטן", "ופוסל", "באשה", "ובאנדרוגינוס:"]
def paragraph15 : List String := ["הכל", "כשירין", "להזות", "לאתויי", "מאי", "לאתויי", "ערל", "וכדר\"א", "דא\"ר", "אלעזר", "ערל", "שהזה", "הזאתו", "כשרה:"]

def words : List String := paragraph14 ++ paragraph15
abbrev fitToSanctify (yehudaView minor woman : Bool) := if yehudaView then !woman else !minor
abbrev sprinklingValid (uncircumcised elazarRule : Bool) := !uncircumcised || elazarRule

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 36).take 1 = ["אלעזר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 6 = ["רבי", "יהודה", "מכשיר", "בקטן", "ופוסל", "באשה"]) ∧
    (fitToSanctify true true false = true ∧ fitToSanctify false m true = !m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 37).take 3 = ["ערל", "שהזה", "הזאתו"]) ∧
    (sprinklingValid true e = e ∧ sprinklingValid false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MinorWomanAndUncircumcisedAtTheHeifer
