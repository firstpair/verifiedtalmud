import VerifiedTalmud.Catalog
/-! 8a:13–14. The flags mark that intentional violation of the matter carries karet and that its unwitting violation brings a sin offering. The court is liable only for such a matter; the question is where the Rabbis learn it. The flags mark that the rule concerns the whole Torah and that the verse juxtaposes it with idolatry. With both, every transgression is treated like idolatry, which needs karet for intentional violation. -/
namespace Talmud.LearnedFromIdolatryOrFromTheWordAleha
open Catalog

def paragraph13 : List String := ["הניחא", "למאן", "דמפיק", "לה", "לעליה", "לג\"ש", "כדאמרן", "אלא", "לרבנן", "דמפקי", "לה", "לעליה", "לעריות", "וצרות", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת", "מנא", "להו"]
def paragraph14 : List String := ["נפקא", "להו", "מדמתני", "ליה", "ר'", "יהושע", "בן", "לוי", "לבריה", "(במדבר", "טו,", "כט)", "תורה", "אחת", "יהיה", "לכם", "לעושה", "בשגגה", "והנפש", "אשר", "תעשה", "ביד", "רמה", "וגו'", "הוקשה", "כל", "התורה", "כולה", "לעבודת", "כוכבים", "מה", "עבודת", "כוכבים", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת", "אף", "כאן", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת"]

def words : List String := paragraph13 ++ paragraph14
abbrev courtLiable (karetIfIntentional offeringIfUnwitting : Bool) : Bool := karetIfIntentional && offeringIfUnwitting
abbrev likeIdolatry (wholeTorah juxtaposed : Bool) : Bool := wholeTorah && juxtaposed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 26).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (k o : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 8).take 6 = ["לרבנן", "דמפקי", "לה", "לעליה", "לעריות", "וצרות"]) ∧
    (courtLiable k o = true ↔ k = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases o <;> decide

theorem consequence (w j : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 45).take 6 = ["הוקשה", "כל", "התורה", "כולה", "לעבודת", "כוכבים"]) ∧
    (likeIdolatry w j = true ↔ w = true ∧ j = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases j <;> decide

end Talmud.LearnedFromIdolatryOrFromTheWordAleha
