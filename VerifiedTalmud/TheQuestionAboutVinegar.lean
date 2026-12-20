import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 68b:18. Read the question with Rava’s preceding distinction about detrimental flavor. Replace beer with vinegar and isolate the flavor issue from surviving pieces of the mouse. Assume other conditions fixed. Rav Hillel cites a case to Rav Ashi that is then distinguished on account of disintegration. A case containing fragments fails the isolated test under either flavor assumption. -/
namespace Talmud.TheQuestionAboutVinegar
open Catalog

def words : List String := ["איבעיא", "להו"]
def context68bp17 : List String := ["אמר", "רבא", "הלכתא", "נותן", "טעם", "לפגם", "מותר", "ועכברא", "בשיכרא", "לא", "ידענא", "מאי", "טעמא", "דרב", "אי", "משום", "דקסבר", "נותן", "טעם", "לפגם", "אסור", "ולית", "הלכתא", "כוותיה", "אי", "משום", "דקסבר", "נותן", "טעם", "לפגם", "מותר", "ועכברא", "בשיכרא", "אשבוחי", "משבח"]
def context69ap1 : List String := ["נפל", "לגו", "חלא", "מאי", "א\"ל", "רב", "הילל", "לרב", "אשי", "הוה", "עובדא", "בי", "רב", "כהנא", "ואסר", "רב", "כהנא", "א\"ל", "ההוא", "אימרטוטי", "אימרטט"]


def decidesTaste (fragments : Bool) := !fragments
def favorable (detriment fragments : Bool) := detriment && decidesTaste fragments

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context68bp17.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-hillel» then decide ((context69ap1.drop 5).take 2 = ["רב", "הילל"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context69ap1.drop 14).take 3 = ["ואסר", "רב", "כהנא"]) else
  if p = «rav-ashi» then decide ((context69ap1.drop 7).take 2 = ["לרב", "אשי"]) else
  false

theorem issue (detrimental : Bool) :
    (inPassage «rava» = true ∧
     (context69ap1.drop 0).take 4 = ["נפל", "לגו", "חלא", "מאי"] ∧
     (words.drop 0).take 2 = ["איבעיא", "להו"]) ∧
    (favorable detrimental false = detrimental) := by
  refine ⟨by decide, ?_⟩
  cases detrimental <;> decide

theorem counterexample (detrimental : Bool) :
    (inPassage «rav-hillel» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-ashi» = true ∧
     (context69ap1.drop 0).take 4 = ["נפל", "לגו", "חלא", "מאי"] ∧
     (context69ap1.drop 18).take 3 = ["ההוא", "אימרטוטי", "אימרטט"] ∧
     (words.drop 0).take 2 = ["איבעיא", "להו"]) ∧
    (favorable detrimental true = false ∧ decidesTaste true = false) := by
  refine ⟨by decide, ?_⟩
  cases detrimental <;> decide

end Talmud.TheQuestionAboutVinegar
