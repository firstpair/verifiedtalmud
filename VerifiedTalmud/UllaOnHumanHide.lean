import VerifiedTalmud.Catalog
/-! 55a:11–13. The flags mark Torah impurity and rabbinic decree. Ulla says it is pure by Torah law and impure only by decree. Lest a person make rugs of his parents’ skin; so it is impure by decree. -/
namespace Talmud.UllaOnHumanHide
open Catalog

def paragraph11 : List String := ["הא", "איתמר", "עלה", "אמר", "עולא", "דבר", "תורה", "עור", "אדם", "טהור", "ומאי", "טעמא", "אמרו", "טמא", "גזרה", "שמא", "יעשה", "אדם", "עורות", "אביו", "ואמו", "שטיחין", "לחמור"]
def paragraph12 : List String := ["ואיכא", "דאמרי", "הרי", "עור", "דאין", "גזעו", "מחליף", "ותנן", "וחכמים", "פוסלין", "ואפי'", "רבי", "מאיר", "לא", "קא", "מכשר", "אלא", "דקריר", "בשרא", "וחייא", "ולעולם", "אין", "גזעו", "מחליף", "ואמר", "עולא", "דבר", "תורה", "עור", "אדם", "טהור"]
def paragraph13 : List String := ["כי", "איתמר", "דעולא", "אסיפא", "איתמר", "וכולן", "שעבדן", "או", "שהילך", "בהן", "כדי", "עבודה", "טהורין", "חוץ", "מעור", "אדם", "ואמר", "עולא", "דבר", "תורה", "עור", "אדם", "כי", "עבדו", "טהור", "ומה", "טעם", "אמרו", "טמא", "גזרה", "שמא", "יעשה", "אדם", "עור", "אביו", "ואמו", "שטיחין"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev impure (byTorah decree : Bool) : Bool := byTorah || decree
abbrev ruler : Person := «ulla»

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 4).take 1 = ["עולא"]) else
  if p = «rabbi-meir» then decide ((words.drop 34).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 7 = ["אמר", "עולא", "דבר", "תורה", "עור", "אדם", "טהור"]) ∧
    (impure false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 83).take 8 = ["גזרה", "שמא", "יעשה", "אדם", "עור", "אביו", "ואמו", "שטיחין"]) ∧
    (ruler = «ulla» ∧ impure false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UllaOnHumanHide
