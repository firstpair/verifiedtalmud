import VerifiedTalmud.Catalog
/-! 71a:12–14. The flags select Rabbi Eliezer’s view, then say the convert was circumcised and immersed. On the anonymous view a convert who was circumcised but did not immerse is not yet a convert and may not eat. For Rabbi Eliezer a convert who was circumcised but has not immersed is a full convert, so the phrase is not needed to exclude him. He reads “any man” as ordinary language. -/
namespace Talmud.ConvertCircumcisedNotImmersed
open Catalog

def paragraph12 : List String := ["אלא", "לאתויי", "גר", "שמל", "ולא", "טבל", "וקטן", "שנולד", "כשהוא", "מהול", "וקסבר", "צריך", "להטיף", "ממנו", "דם", "ברית"]
def paragraph13 : List String := ["ור'", "אליעזר", "לטעמיה", "דאמר", "גר", "שמל", "ולא", "טבל", "גר", "מעליא", "הוא", "וקסבר", "קטן", "כשנולד", "מהול", "אין", "צריך", "להטיף", "ממנו", "דם", "ברית"]
def paragraph14 : List String := ["ור'", "אליעזר", "האי", "איש", "איש", "מאי", "עביד", "ליה", "דברה", "תורה", "כלשון", "בני", "אדם"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev properConvert (eliezer circumcised immersed : Bool) : Bool := circumcised && (immersed || eliezer)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 16).take 3 = ["ור'", "אליעזר", "לטעמיה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 6 = ["אלא", "לאתויי", "גר", "שמל", "ולא", "טבל"]) ∧
    (properConvert false true false = false ∧ properConvert e true true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 7 = ["גר", "שמל", "ולא", "טבל", "גר", "מעליא", "הוא"]) ∧
    (properConvert true true false = true ∧ properConvert true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConvertCircumcisedNotImmersed
