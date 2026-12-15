import VerifiedTalmud.Catalog
/-! 66b:7–8. In her dialect butzinei meant lamps, not the small gourds he meant. The first flag says his word was ambiguous between dialects, the second that she knew his Babylonian dialect. You did your husband’s will; may God give you two sons like Bava ben Buta. The first flag says she did her husband’s will, the second that the judge forgave the insult; he blesses her only because both hold. -/
namespace Talmud.LampsBrokenOnBavaBenButa
open Catalog

def paragraph7 : List String := ["ההוא", "בר", "בבל", "דסליק", "לארעא", "דישראל", "נסיב", "איתתא", "אמר", "לה", "בשילי", "לי", "תרי", "טלפי", "בשילה", "ליה", "תרי", "טלפי", "רתח", "עלה", "למחר", "אמר", "לה", "בשילי", "לי", "גריוא", "בשילה", "ליה", "גריוא", "אמר", "לה", "זילי", "אייתי", "לי", "תרי", "בוציני", "אזלת", "ואייתי", "ליה", "תרי", "שרגי"]
def paragraph8 : List String := ["אמר", "לה", "זילי", "תברי", "יתהון", "על", "רישא", "דבבא", "הוה", "יתיב", "בבא", "בן", "בוטא", "אבבא", "וקא", "דאין", "דינא", "אזלת", "ותברת", "יתהון", "על", "רישיה", "אמר", "לה", "מה", "הדין", "דעבדת", "אמרה", "ליה", "כך", "ציוני", "בעלי", "אמר", "את", "עשית", "רצון", "בעליך", "המקום", "יוציא", "ממך", "שני", "בנים", "כבבא", "בן", "בוטא"]

def words : List String := paragraph7 ++ paragraph8
abbrev literalObedience (requestAmbiguous wifeKnowsDialect : Bool) : Bool := requestAmbiguous && !wifeKnowsDialect
abbrev blessed (didHusbandsWill judgeForgave : Bool) : Bool := didHusbandsWill && judgeForgave

def inPassage (p : Person) : Bool :=
  if p = «bava-b-buta» then decide ((words.drop 51).take 4 = ["בבא", "בן", "בוטא", "אבבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «bava-b-buta» = true ∧
     (words.drop 36).take 5 = ["אזלת", "ואייתי", "ליה", "תרי", "שרגי"]) ∧
    (literalObedience true false = true ∧ literalObedience a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (h : Bool) :
    (inPassage «bava-b-buta» = true ∧
     (words.drop 74).take 12 = ["את", "עשית", "רצון", "בעליך", "המקום", "יוציא", "ממך", "שני", "בנים", "כבבא", "בן", "בוטא"]) ∧
    (blessed true true = true ∧ blessed false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LampsBrokenOnBavaBenButa
