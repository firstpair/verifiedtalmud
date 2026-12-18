import VerifiedTalmud.Catalog
/-! 68b:1–2. The flag says whether he heeded soft speech. A lost blind man. -/
namespace Talmud.SoftSpeechBreaksABone
open Catalog

def paragraph1 : List String := ["איחננא", "ליה", "כפא", "לקומתיה", "מיניה", "איתבר", "ביה", "גרמא", "אמר", "היינו", "דכתיב", "(משלי", "כה,", "טו)", "ולשון", "רכה", "תשבר", "גרם"]
def paragraph2 : List String := ["חזא", "סמיא", "דהוה", "קא", "טעי", "באורחא", "אסקיה", "לאורחיה", "חזא", "רויא", "דהוה", "קא", "טעי", "באורחא", "אסקיה", "לאורחיה", "חזא", "חדוותא", "דהוו", "קמחדי", "לה", "בכה", "שמעיה", "לההוא", "גברא", "דהוה", "קאמר", "לאושכפא", "עביד", "לי", "מסאני", "לשב", "שני", "אחיך", "חזא", "ההוא", "קסמא", "דהוה", "קסים", "אחיך"]

def words : List String := paragraph1 ++ paragraph2
abbrev broken3204 (softSpeech : Bool) : Bool := softSpeech

theorem textualCase  :
    ((words.drop 0).take 8 = ["איחננא", "ליה", "כפא", "לקומתיה", "מיניה", "איתבר", "ביה", "גרמא"]) ∧
    (broken3204 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 8 = ["חזא", "סמיא", "דהוה", "קא", "טעי", "באורחא", "אסקיה", "לאורחיה"]) ∧
    (broken3204 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoftSpeechBreaksABone
