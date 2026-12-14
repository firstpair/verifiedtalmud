import VerifiedTalmud.Catalog
/-! 25a:2–3. The first flag marks a question put to him; the second marks a question resolved. The first flag marks the injury; the second marks a blemish counted as exposed. The question stayed open. The student sent by Rav Ḥisda is not linked: the catalog has two entries of that name. -/
namespace Talmud.ElderOfNezonyaQuestion
open Catalog

def paragraph2 : List String := ["סבי", "דנזוניא", "לא", "אתו", "לפירקיה", "דרב", "חסדא", "אמר", "ליה", "לרב", "המנונא", "זיל", "צנעינהו", "אזל", "אמר", "להו", "מאי", "טעמא", "לא", "אתו", "רבנן", "לפירקא", "אמרו", "ליה", "אמאי", "ניתי", "דבעינן", "מיניה", "מילתא", "ולא", "פשט", "לן", "אמר", "להו", "מי", "בעיתו", "מינאי", "מידי", "ולא", "פשיטנא", "לכו"]
def paragraph3 : List String := ["בעו", "מיניה", "עבד", "שסרסו", "רבו", "בבצים", "מהו", "כמום", "שבגלוי", "דמי", "או", "לא", "לא", "הוה", "בידיה", "אמרו", "לו", "מה", "שמך", "אמר", "להו", "המנונא", "אמרו", "ליה", "לאו", "המנונא", "אלא", "קרנונא"]

def words : List String := paragraph2 ++ paragraph3
abbrev answered (asked resolved : Bool) : Bool := !asked || resolved
abbrev emancipates (blemish exposed : Bool) : Bool := blemish && exposed

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 1 = ["חסדא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 2).take 5 = ["לא", "אתו", "לפירקיה", "דרב", "חסדא"] ∧
     (words.drop 26).take 6 = ["דבעינן", "מיניה", "מילתא", "ולא", "פשט", "לן"]) ∧
    (answered true false = false ∧ answered false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 43).take 10 = ["עבד", "שסרסו", "רבו", "בבצים", "מהו", "כמום", "שבגלוי", "דמי", "או", "לא"]) ∧
    (emancipates true e = e ∧ emancipates false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ElderOfNezonyaQuestion
