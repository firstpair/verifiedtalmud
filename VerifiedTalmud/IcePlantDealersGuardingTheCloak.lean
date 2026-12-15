import VerifiedTalmud.Catalog
/-! 81a:13–16. The flag says both services are on the same day. Rav Pappa explains it as “guard for me today and I will guard for you tomorrow”, so the owner is not in the bailee’s service at the time. The flag says it was his own turn to bake. It was not his turn; he baked as their wage for guarding his cloak, so they were paid bailees and his presence did not exempt them. -/
namespace Talmud.IcePlantDealersGuardingTheCloak
open Catalog

def paragraph13 : List String := ["תנו", "רבנן", "שמור", "לי", "ואשמור", "לך", "השאילני", "ואשאילך", "שמור", "לי", "ואשאילך", "השאילני", "ואשמור", "לך", "כולן", "נעשו", "שומרי", "שכר", "זה", "לזה", "ואמאי", "שמירה", "בבעלי'", "היא", "א\"ר", "פפא", "דאמר", "ליה", "שמור", "לי", "היום", "ואשמור", "לך", "למחר"]
def paragraph14 : List String := ["הנהו", "אהלויי", "דכל", "יומא", "הוה", "אפי", "לה", "חד", "מינייהו", "ההוא", "יומא", "אמרו", "ליה", "לחד", "מינייהו", "זיל", "אפי", "לן", "אמר", "להו", "נטרו", "לי", "גלימאי", "אדאתא", "פשעו", "בה", "ואגנוב", "אתו", "לקמיה", "דרב", "פפא", "חייבינהו"]
def paragraph15 : List String := ["אמרו", "ליה", "רבנן", "לרב", "פפא", "אמאי", "פשיעה", "בבעלים", "היא", "אכסיף", "לסוף", "איגלאי", "מילתא", "דההוא", "שעתא", "שכרא", "הוה", "קא", "שתי"]
def paragraph16 : List String := ["הניחא", "למאן", "דאמר", "פשיעה", "בבעלים", "פטור", "משום", "הכי", "אכסיף", "אלא", "למ\"ד", "חייב", "אמאי", "אכסיף", "אלא", "ההוא", "יומא", "לאו", "דידיה", "הוה", "ואמרו", "ליה", "לדידי'", "זיל", "אפי", "לן", "את", "ואמר", "להו", "בההוא", "אגרא", "דקא", "אפינא", "לכו", "נטורו", "גלימאי"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev ownerInService (sameDay : Bool) : Bool := sameDay
abbrev liable (sameDay : Bool) : Bool := !ownerInService sameDay
abbrev answers (p : Person) : Bool := decide (p = «rav-pappa»)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 69).take 2 = ["לרב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 8 = ["כולן", "נעשו", "שומרי", "שכר", "זה", "לזה", "ואמאי", "שמירה"]) ∧
    (answers «rav-pappa» = true ∧ liable false = true ∧ liable true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 99).take 6 = ["אלא", "ההוא", "יומא", "לאו", "דידיה", "הוה"]) ∧
    (liable t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.IcePlantDealersGuardingTheCloak
