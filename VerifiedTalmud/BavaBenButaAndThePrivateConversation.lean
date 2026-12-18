import VerifiedTalmud.Catalog
/-! 4a:1–2. The aligned dialogue identifies Herod as the disguised speaker and the target of the proposed curse, and Bava as Master. Track the independent appeals to wealth and qualified leadership. The image of the bird allows another path of disclosure. Compare two possibilities with no additional witness present. -/
namespace Talmud.BavaBenButaAndThePrivateConversation
open Catalog

def paragraph1 : List String := ["אהדר", "ליה", "כלילא", "דיילי", "נקרינהו", "לעיניה", "יומא", "חד", "אתא", "ויתיב", "קמיה", "אמר", "חזי", "מר", "האי", "עבדא", "בישא", "מאי", "קא", "עביד", "אמר", "ליה", "מאי", "אעביד", "ליה", "אמר", "ליה", "נלטייה", "מר", "אמר", "ליה", "[כתיב]", "(קהלת", "י,", "כ)", "גם", "במדעך", "מלך", "אל", "תקלל", "אמר", "ליה", "האי", "לאו", "מלך", "הוא", "אמר", "ליה", "וליהוי", "עשיר", "בעלמא", "וכתיב", "(קהלת", "י,", "כ)", "ובחדרי", "משכבך", "אל", "תקלל", "עשיר", "ולא", "יהא", "אלא", "נשיא", "וכתיב", "(שמות", "כב,", "כז)", "ונשיא", "בעמך", "לא", "תאור"]
def paragraph2 : List String := ["אמר", "ליה", "בעושה", "מעשה", "עמך", "והאי", "לאו", "עושה", "מעשה", "עמך", "אמר", "ליה", "מסתפינא", "מיניה", "אמר", "ליה", "ליכא", "איניש", "דאזיל", "דלימא", "ליה", "דאנא", "ואת", "יתיבנא", "אמר", "ליה", "כתיב", "(קהלת", "י,", "כ)", "כי", "עוף", "השמים", "יוליך", "את", "הקול", "ובעל", "כנפים", "יגיד", "דבר"]

def words : List String := paragraph1 ++ paragraph2
abbrev restraint1314 (king wealthy leader qualified : Bool) := king || wealthy || (leader && qualified)
abbrev private1314 (witness otherRoute : Bool) := !witness && !otherRoute

def inPassage (p : Person) : Bool :=
  if p = «herod» then decide ((words.drop 14).take 3 = ["האי", "עבדא", "בישא"]) else
  if p = «bava-b-buta» then decide ((words.drop 13).take 1 = ["מר"]) else
  false

theorem textualCase (w l q : Bool) :
    (inPassage «herod» = true ∧
     inPassage «bava-b-buta» = true ∧
     (words.drop 35).take 5 = ["גם", "במדעך", "מלך", "אל", "תקלל"] ∧
     (words.drop 55).take 5 = ["ובחדרי", "משכבך", "אל", "תקלל", "עשיר"] ∧
     (words.drop 68).take 4 = ["ונשיא", "בעמך", "לא", "תאור"]) ∧
    (restraint1314 false w l q = true ↔ w = true ∨ (l = true ∧ q = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> cases q <;> decide

theorem consequence  :
    (inPassage «herod» = true ∧
     inPassage «bava-b-buta» = true ∧
     (words.drop 88).take 5 = ["ליכא", "איניש", "דאזיל", "דלימא", "ליה"] ∧
     (words.drop 102).take 6 = ["כי", "עוף", "השמים", "יוליך", "את", "הקול"]) ∧
    (private1314 false false = true ∧ private1314 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BavaBenButaAndThePrivateConversation
