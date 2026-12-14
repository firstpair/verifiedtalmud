import VerifiedTalmud.Catalog
/-! 10b:11. The first flag marks Israel, the second charity done to taunt. The text names him Rabbi Eliezer HaModa’i; he is taken as the catalog’s Rabbi Elazar HaModa’i. They do it only to taunt Israel. -/
namespace Talmud.CharityOfTheNations
open Catalog

def words : List String := ["אמר", "רבן", "גמליאל", "עדיין", "אנו", "צריכין", "למודעי", "רבי", "אליעזר", "המודעי", "אומר", "צדקה", "תרומם", "גוי", "אלו", "ישראל", "דכתיב", "ומי", "כעמך", "ישראל", "גוי", "אחד", "וחסד", "לאומים", "חטאת", "כל", "צדקה", "וחסד", "שעכו\"ם", "עושין", "חטא", "הוא", "להן", "שאין", "עושין", "אלא", "לחרף", "אותנו", "בו", "שנאמר", "(ירמיהו", "מ,", "ג)", "ויבא", "ויעש", "ה'", "כאשר", "דבר", "כי", "חטאתם", "לה'", "ולא", "שמעתם", "בקולו", "והיה", "לכם", "הדבר", "הזה"]

abbrev charityIsSin (israel toTaunt : Bool) := !israel && toTaunt

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 0).take 4 = ["אמר", "רבן", "גמליאל", "עדיין"]) else
  if p = «rabbi-elazar-hamodai» then decide ((words.drop 8).take 3 = ["אליעזר", "המודעי", "אומר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-elazar-hamodai» = true ∧
     (words.drop 11).take 5 = ["צדקה", "תרומם", "גוי", "אלו", "ישראל"]) ∧
    (charityIsSin true t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-elazar-hamodai» = true ∧
     (words.drop 33).take 5 = ["שאין", "עושין", "אלא", "לחרף", "אותנו"]) ∧
    (charityIsSin false true = true ∧ charityIsSin false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CharityOfTheNations
