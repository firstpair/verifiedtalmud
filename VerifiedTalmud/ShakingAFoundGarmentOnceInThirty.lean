import VerifiedTalmud.Catalog
/-! 29b:19–24. Rabbi Yoḥanan tells one with a weaver at home to shake his garment daily; shaking every day harms it, while once in thirty days helps it. He should wear (Roman) linen, use (white) glass vessels and hire workers without sitting with them: three ways. -/
namespace Talmud.ShakingAFoundGarmentOnceInThirty
open Catalog

def paragraph19 : List String := ["מצא", "כסות", "מנערה", "אחד", "לשלשים", "יום:", "למימרא", "דניעור", "מעלי", "לה", "והאמר", "רבי", "יוחנן", "מי", "שיש", "לו", "גרדי", "אומן", "בתוך", "ביתו", "ינער", "כסותו", "בכל", "יום", "אמרי", "בכל", "יום", "קשי", "לה", "אחד", "לשלשים", "יום", "מעלי", "לה"]
def paragraph20 : List String := ["איבעית", "אימא", "לא", "קשיא", "הא", "בחד", "והא", "בתרי"]
def paragraph21 : List String := ["איבעית", "אימא", "לא", "קשיא", "הא", "בידא", "והא", "בחוטרא"]
def paragraph22 : List String := ["איבעית", "אימא", "לא", "קשיא", "הא", "בדעמרא", "הא", "בדכיתנא"]
def paragraph23 : List String := ["א\"ר", "יוחנן", "כסא", "דחרשין", "ולא", "כסא", "דפושרין", "ולא", "אמרן", "אלא", "בכלי", "מתכות", "אבל", "בכלי", "חרש", "לית", "לן", "בה", "ובכלי", "מתכות", "נמי", "לא", "אמרן", "אלא", "דלא", "צויץ", "אבל", "דצויץ", "לית", "לן", "בה", "ולא", "אמרן", "אלא", "דלא", "שדא", "ביה", "ציביא", "אבל", "שדא", "ביה", "ציביא", "לית", "לן", "בה:"]
def paragraph24 : List String := ["וא\"ר", "יוחנן", "מי", "שהניח", "לו", "אביו", "מעות", "הרבה", "ורוצה", "לאבדן", "ילבש", "בגדי", "פשתן", "וישתמש", "בכלי", "זכוכית", "וישכור", "פועלים", "ואל", "ישב", "עמהן", "ילבש", "בכלי", "פשתן", "בכתנא", "רומיתא", "וישתמש", "בכלי", "זכוכית", "בזוגיתא", "חיורתא", "וישכור", "פועלים", "ואל", "ישב", "עמהן", "תרגומא"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22 ++ paragraph23 ++ paragraph24
abbrev shakeHelps (interval days : Nat) : Bool := decide (interval = days)
abbrev wasteWays (linen glass workers : Nat) : Nat := linen + glass + workers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 29).take 5 = ["אחד", "לשלשים", "יום", "מעלי", "לה"]) ∧
    (shakeHelps 30 30 = true ∧ shakeHelps 1 30 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 113).take 6 = ["ילבש", "בגדי", "פשתן", "וישתמש", "בכלי", "זכוכית"]) ∧
    (a = 1 → b = 1 → c = 1 → wasteWays a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold wasteWays
  omega

end Talmud.ShakingAFoundGarmentOnceInThirty
