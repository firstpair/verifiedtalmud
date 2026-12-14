import VerifiedTalmud.Catalog
/-! 51b:10–11. The first flag marks an item of adornment, the second that it was found on or with the idol. Silver and gold on the idol are adornment and are forbidden. Only adornment is forbidden; an item that is not adornment is permitted even when found with the idol. -/
namespace Talmud.WithThemLikeOnThem
open Catalog

def paragraph10 : List String := ["גמ׳", "מנהני", "מילי", "א\"ר", "חייא", "בר", "יוסף", "א\"ר", "אושעיא", "כתוב", "אחד", "אומר", "(דברים", "כט,", "טז)", "ותראו", "את", "שקוציהם", "ואת", "גלוליהם", "עץ", "ואבן", "כסף", "וזהב", "אשר", "עמהם", "וכתוב", "אחד", "אומר", "(דברים", "ז,", "כה)", "לא", "תחמוד", "כסף", "וזהב", "עליהם", "הא", "כיצד"]
def paragraph11 : List String := ["עמהם", "דומיא", "דעליהם", "מה", "עליהם", "דבר", "של", "נוי", "אסור", "שאינו", "של", "נוי", "מותר", "אף", "עמהם", "דבר", "של", "נוי", "אסור", "ושאינו", "של", "נוי", "מותר"]

def words : List String := paragraph10 ++ paragraph11
abbrev foundForbidden (ornament foundWithIdol : Bool) : Bool := foundWithIdol && ornament

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-yosef» then decide ((words.drop 3).take 4 = ["א\"ר", "חייא", "בר", "יוסף"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 7).take 3 = ["א\"ר", "אושעיא", "כתוב"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 32).take 5 = ["לא", "תחמוד", "כסף", "וזהב", "עליהם"]) ∧
    (foundForbidden true true = true ∧ foundForbidden o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-hiyya-b-yosef» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 42).take 10 = ["מה", "עליהם", "דבר", "של", "נוי", "אסור", "שאינו", "של", "נוי", "מותר"]) ∧
    (foundForbidden false w = false ∧ foundForbidden true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WithThemLikeOnThem
