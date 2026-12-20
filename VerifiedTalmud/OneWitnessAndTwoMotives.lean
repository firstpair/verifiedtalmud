import VerifiedTalmud.Catalog
/-! 93b:11, 93b:12. The alternative version permits relying even on the woman’s own account in the first direction. Model the disputed need for independent checking in the second direction, holding discoverability fixed. Treat attraction to the prospective brother in one version and aversion in the other as proposed reasons to skip checking. Either assumption leaves the discovery-based rationale unchanged. -/
namespace Talmud.OneWitnessAndTwoMotives
open Catalog

def paragraph11 : List String := ["ואיכא", "דאמר", "הא", "לא", "תיבעי", "לך", "דאפילו", "איהי", "נמי", "מהימנא", "דתנן", "האשה", "שאמרה", "מת", "בעלי", "תנשא", "מת", "בעלי", "תתייבם", "כי", "תיבעי", "לך", "למישרי", "יבמה", "לעלמא"]
def paragraph12 : List String := ["מ\"ט", "דעד", "אחד", "משום", "דמילתא", "דעבידא", "לאיגלויי", "לא", "משקר", "הכא", "נמי", "לא", "משקר", "או", "דלמא", "טעמא", "דעד", "אחד", "משום", "דאיהי", "דייקא", "ומינסבא", "והא", "לא", "דייקא", "ומינסבא", "דמיסנא", "הוא"]
def context93bp7 : List String := ["בעו", "מיניה", "מרב", "ששת", "עד", "אחד", "ביבמה", "מהו", "טעמא", "דעד", "אחד", "משום", "דמילתא", "דעבידא", "לאיגלויי", "לא", "משקר", "והכא", "נמי", "לא", "משקר", "או", "דלמא", "טעמא", "דעד", "אחד", "משום", "דאיהי", "דייקא", "ומינסבא", "והכא", "כיון", "דזימנין", "דרחמא", "ליה", "לא", "דייקא", "ומינסבא"]
def context94ap1 : List String := ["דסניא", "ליה", "אמר", "להו", "רב", "ששת", "תניתוה", "אמרו", "לה", "מת", "בעליך", "ואח\"כ", "מת", "בנך", "ונשאת", "ואח\"כ", "אמרו", "לה", "חילוף", "היו", "הדברים", "תצא", "והולד", "ראשון", "ואחרון", "ממזר"]
def words : List String := paragraph11 ++ paragraph12

def trusted (discoverable willCheck trustDiscovery : Bool) :=
  if trustDiscovery then discoverable else willCheck

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context93bp7.drop 2).take 2 = ["מרב", "ששת"]) else
  false

theorem directionOfReport (checks : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (context93bp7.drop 32).take 3 = ["דזימנין", "דרחמא", "ליה"] ∧
     (words.drop 19).take 6 = ["כי", "תיבעי", "לך", "למישרי", "יבמה", "לעלמא"]) ∧
    (trusted true checks true ≠ trusted true checks false ↔ checks = false) := by
  refine ⟨by decide, ?_⟩
  cases checks <;> decide

theorem differentIncentives (desire aversion useDiscovery : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (context93bp7.drop 32).take 3 = ["דזימנין", "דרחמא", "ליה"] ∧
     (context94ap1.drop 0).take 2 = ["דסניא", "ליה"] ∧
     (words.drop 40).take 7 = ["טעמא", "דעד", "אחד", "משום", "דאיהי", "דייקא", "ומינסבא"]) ∧
    (trusted true (!desire) useDiscovery ≠ trusted true (!aversion) useDiscovery ↔ useDiscovery = false ∧ desire ≠ aversion) := by
  refine ⟨by decide, ?_⟩
  cases desire <;> cases aversion <;> cases useDiscovery <;> decide

end Talmud.OneWitnessAndTwoMotives
