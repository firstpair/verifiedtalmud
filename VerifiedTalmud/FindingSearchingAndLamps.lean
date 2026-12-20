import VerifiedTalmud.Catalog
/-! 7b:14, 7b:15. In Rav Ḥisda’s series, the finding in Exodus links to the finding in Genesis, which is narrated together with searching. Assume the two later links. Both of these earlier links are still required. Use Zephaniah for searching with lamps and Proverbs for the singular lamp. In the school of Rabbi Yishmael’s wording this is a textual reminder. The model checks the chain, without deriving a binding law from the association. -/
namespace Talmud.FindingSearchingAndLamps
open Catalog

def paragraph14 : List String := ["מציאה", "ממציאה", "כתיב", "הכא", "(שמות", "יב,", "יט)", "שבעת", "ימים", "שאור", "לא", "ימצא", "בבתיכם", "וכתיב", "התם", "(בראשית", "מד,", "יב)", "ויחפש", "בגדול", "החל", "ובקטן", "כלה", "וימצא", "ומציאה", "מחיפוש", "דידיה"]
def paragraph15 : List String := ["וחיפוש", "מנרות", "דכתיב", "(צפניה", "א,", "יב)", "בעת", "ההיא", "אחפש", "את", "ירושלים", "בנרות", "ונרות", "מנר", "דכתיב", "(משלי", "כ,", "כז)", "נר", "(אלהים)", "[ה']", "נשמת", "אדם", "חופש", "כל", "חדרי", "בטן"]
def context7bp13 : List String := ["לאור", "הנר", "וכו':", "מנא", "הני", "מילי", "אמר", "רב", "חסדא", "למדנו", "מציאה", "ממציאה", "ומציאה", "מחיפוש", "וחיפוש", "מחיפוש", "וחיפוש", "מנרות", "ונרות", "מנר"]
def context7bp16 : List String := ["תנא", "דבי", "ר'", "ישמעאל", "לילי", "י\"ד", "בודקים", "את", "החמץ", "לאור", "הנר", "אף", "על", "פי", "שאין", "ראיה", "לדבר", "זכר", "לדבר", "שנאמר", "שבעת", "ימים", "שאור", "לא", "ימצא", "ואומר", "ויחפש", "בגדול", "החל", "ובקטן", "כלה", "ואומר", "בעת", "ההיא", "אחפש", "את", "ירושלים", "בנרות", "ואומר", "נר", "(אלהים)", "[ה']", "נשמת", "אדם", "חופש"]
def words : List String := paragraph14 ++ paragraph15

def links (found searched lamps singleLamp : Bool) :=
  found && searched && lamps && singleLamp

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context7bp13.drop 6).take 3 = ["אמר", "רב", "חסדא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context7bp16.drop 3).take 2 = ["ישמעאל", "לילי"]) else
  false

theorem early (f s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 2 = ["מציאה", "ממציאה"] ∧
     (words.drop 18).take 6 = ["ויחפש", "בגדול", "החל", "ובקטן", "כלה", "וימצא"]) ∧
    (links f s true true = false ↔ f = false ∨ s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem later (f s l : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context7bp16.drop 11).take 8 = ["אף", "על", "פי", "שאין", "ראיה", "לדבר", "זכר", "לדבר"] ∧
     (words.drop 33).take 6 = ["בעת", "ההיא", "אחפש", "את", "ירושלים", "בנרות"] ∧
     (words.drop 39).take 2 = ["ונרות", "מנר"]) ∧
    (links f s l true ≠ links f s l false ↔ f = true ∧ s = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> cases l <;> decide

end Talmud.FindingSearchingAndLamps
