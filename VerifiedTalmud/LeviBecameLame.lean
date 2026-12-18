import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 25a:17–18. Levi who decreed the fast is taken as Levi ben Sisi, the disciple of Rabbi who also showed the bow before him. Rabbi Elazar, who draws the lesson, is not linked. The flags mark his words toward Heaven and his demonstration of the bow. The answer is that both caused it. -/
namespace Talmud.LeviBecameLame
open Catalog

def paragraph17 : List String := ["לוי", "גזר", "תעניתא", "ולא", "אתא", "מיטרא", "אמר", "לפניו", "רבונו", "של", "עולם", "עלית", "וישבת", "במרום", "ואין", "אתה", "מרחם", "על", "בניך", "אתא", "מיטרא", "ואיטלע", "אמר", "רבי", "אלעזר", "לעולם", "אל", "יטיח", "אדם", "דברים", "כלפי", "מעלה", "שהרי", "אדם", "גדול", "הטיח", "דברים", "כלפי", "מעלה", "ואיטלע", "ומנו", "לוי"]
def paragraph18 : List String := ["והא", "גרמא", "ליה", "והא", "לוי", "אחוי", "קידה", "קמיה", "דרבי", "ואיטלע", "הא", "והא", "גרמא", "ליה"]

def words : List String := paragraph17 ++ paragraph18
abbrev greatManStruck (p : Person) (reproachedHeaven : Bool) : Bool := reproachedHeaven && (if p = «levi-b-sisi» then true else false)
abbrev lame (reproach bowing : Bool) := reproach && bowing

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 3 = ["לוי", "גזר", "תעניתא"]) else
  if p = «rabi» then decide ((words.drop 49).take 2 = ["קמיה", "דרבי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((paragraph17.drop 22).take 4 = ["אמר", "רבי", "אלעזר", "לעולם"]) else
  false

theorem textualCase  :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    ((inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 40).take 2 = ["ומנו", "לוי"]) ∧
    (greatManStruck «levi-b-sisi» true = true ∧ greatManStruck «levi-b-sisi» false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r b : Bool) :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    ((inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 52).take 4 = ["הא", "והא", "גרמא", "ליה"]) ∧
    (lame r b = true ↔ r = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

end Talmud.LeviBecameLame
