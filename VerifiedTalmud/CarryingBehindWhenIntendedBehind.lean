import VerifiedTalmud.Catalog
/-! 92b:4–5. The first flag records that he meant to carry it behind him, the second that it came to be carried behind him. Rabbi Elazar finds the two inferences from the mishna contradictory; Rav Ashi resolves them. On Rav Ashi’s “not only” reading, one who meant to carry the object behind him is liable wherever it came to rest: he intended lesser safekeeping and achieved better. -/
namespace Talmud.CarryingBehindWhenIntendedBehind
open Catalog

def paragraph4 : List String := ["אלא", "מאי", "קושיא", "דיוקא", "דמתני'", "קשיא", "המתכוין", "להוציא", "לפניו", "ובא", "לו", "לאחריו", "פטור", "הא", "לאחריו", "ובא", "לו", "לאחריו", "חייב", "אימא", "סיפא", "לאחריו", "ובא", "לו", "לפניו", "הוא", "דחייב", "הא", "לאחריו", "ובא", "לו", "לאחריו", "פטור", "א\"ר", "אלעזר", "תברא", "מי", "ששנה", "זו", "לא", "שנה", "זו"]
def paragraph5 : List String := ["אמר", "רב", "אשי", "מאי", "קושיא", "דילמא", "לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "לאחריו", "ובא", "לו", "לאחריו", "דחייב", "דאיתעבידא", "מחשבתו", "אלא", "אפילו", "לאחריו", "ובא", "לו", "לפניו", "איצטריכא", "ליה", "סלקא", "דעתך", "אמינא", "הואיל", "ולא", "איתעביד", "מחשבתו", "לא", "ליחייב", "קמ\"ל", "דנתכוון", "לשמירה", "פחותה", "ועלתה", "בידו", "שמירה", "מעולה", "דחייב"]

def words : List String := paragraph4 ++ paragraph5
abbrev carryLiable (intendBehind cameBehind : Bool) := intendBehind || !cameBehind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 34).take 2 = ["אלעזר", "תברא"]) else
  if p = «rav-ashi» then decide ((words.drop 42).take 4 = ["אמר", "רב", "אשי", "מאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 7 = ["המתכוין", "להוציא", "לפניו", "ובא", "לו", "לאחריו", "פטור"]) ∧
    (carryLiable false true = false ∧ carryLiable false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 61).take 5 = ["אפילו", "לאחריו", "ובא", "לו", "לפניו"]) ∧
    (carryLiable true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CarryingBehindWhenIntendedBehind
