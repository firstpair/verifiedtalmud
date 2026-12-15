import VerifiedTalmud.Catalog
/-! 69a:2–3. Seven pieces, one from each of seven houses; the inputs are houses and pieces per house. He sits inside and another man outside, and they exchange the formula about the blind man eating; the flags mark the patient inside and the other man outside. -/
namespace Talmud.RemediesForNightBlindness
open Catalog

def paragraph2 : List String := ["לשברירי", "דליליא", "ניתי", "שודרא", "ברקא", "וניסר", "חדא", "כרעא", "מיניה", "וחדא", "כרעא", "מכלבא", "וניטרפו", "ינוקי", "חספא", "אבתריה", "ולימרו", "ליה", "אסא", "כלבא", "אכסא", "תרנגולא", "וליגבי", "שב", "אומצי", "משבעה", "בתי", "וליתבינהו", "ניהליה", "בצינורא", "דדשא", "וניכלינהו", "בקלקולי", "דמתא", "בתר", "הכי", "לפשוט", "שודרא", "ברקא", "ונימרו", "הכי", "שברירי", "דפלוני", "בר", "פלוניתא", "שבקינהו", "לפלוני", "בר", "פלוניתא", "וליחרו", "לכלבא", "בבביתא", "דעיניה"]
def paragraph3 : List String := ["לשברירי", "דיממא", "ליתי", "שבעה", "סומקי", "מגווא", "דחיותא", "וניטוינהו", "אחספא", "דאומנא", "וליתיב", "איהו", "מגואי", "ואיניש", "אחרינא", "מאבראי", "ונימא", "ליה", "עוירא", "הב", "לי", "דאיכול", "ונימא", "ליה", "האיך", "פתיחא", "סב", "איכול", "ובתר", "דאכיל", "ליתבריה", "לחספא", "דאי", "לא", "הדרי", "עילויה"]

def words : List String := paragraph2 ++ paragraph3
abbrev pieces (houses perHouse : Nat) : Nat := houses * perHouse
abbrev roles (inside outside : Bool) : Bool := inside && outside

theorem textualCase (h : Nat) :
    ((words.drop 23).take 4 = ["שב", "אומצי", "משבעה", "בתי"]) ∧
    (pieces 7 1 = 7 ∧ pieces h 1 = h) := by
  refine ⟨by decide, ?_⟩
  unfold pieces
  omega

theorem consequence (o : Bool) :
    ((words.drop 63).take 6 = ["וליתיב", "איהו", "מגואי", "ואיניש", "אחרינא", "מאבראי"]) ∧
    (roles true true = true ∧ roles false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RemediesForNightBlindness
