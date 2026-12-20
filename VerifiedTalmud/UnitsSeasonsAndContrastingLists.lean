import VerifiedTalmud.Catalog
/-! 69b:3, 69b:14, 69b:18, 69b:19, 69b:20. Use the aligned gloss of one quarter of a log. Four quarter units represent one log, with no conversion to a modern dose. This formalizes the historical wording only. Read linen in the summer clause and cotton in the winter one. This contrasts two textual assignments before the alternative expression. The paragraph marks an alternative and distinguishes two subjects. Index the two clauses by their positions. Exchanging their labels and reversing the selection preserves which position is identified. The account of external fever gives two separate groups of three and alternates two positions. A two-step cycle returns to its starting index. No biological effect is modeled. Record the two seven-counts in the internal fever passage. Assuming each of the seven furrows contributed at least one of the seven handfuls, each must have contributed exactly one. The closing alternative runs over the page and supplies a different last clause. -/
namespace Talmud.UnitsSeasonsAndContrastingLists
open Catalog

def paragraph3 : List String := ["למורסא", "אנפקא", "דחמרא", "באהלא", "תולאנא"]
def paragraph14 : List String := ["לרושחתא", "ליתי", "אקיקא", "ואילווא", "ואספירכא", "ומרתכא", "וחומרתא", "דפילון", "ושיאפא", "דחמימתא", "ונינקט", "בשחקי", "דכיתנא", "בקייטא", "ודעמר", "גופנא", "בסיתוא", "ואי", "לא", "לישתי", "שיכרא", "מרקא"]
def paragraph18 : List String := ["ואי", "לא", "ליתי", "כינה", "דזכר", "ונקבה", "וליתלי", "ליה", "לאיש", "באמה", "ולאשה", "באותו", "מקום", "וכי", "משתין", "נשתין", "אסיסנא", "יבישתא", "בצינורא", "דדשא", "ונעיין", "בחומרתא", "דנפק'", "מיניה", "דמעליא", "לכולהו", "צימרא"]
def paragraph19 : List String := ["לצימרא", "ברא", "ליתי", "תלתא", "גריבי", "סופלי", "ותלתא", "גריבי", "אטרף", "אדרא", "ונישלוקינהו", "כל", "חד", "לחודיה", "וליתיב", "בינייהו", "ולתבינהו", "בתרתי", "משיכלי", "וניתי", "פתורא", "וננח", "עילויה", "וניקום", "מעילוי", "האי", "ולותיב", "עילוי", "האי", "ומעילוי", "האי", "ולותיב", "עילוי", "האי", "עד", "דניסק", "ביה", "הבלא", "ולסחי", "מינייהו", "וכי", "שתי", "ממיא", "דאדרא", "לישתי", "ממיא", "דסופלי", "לא", "לישתי", "משום", "דמיעקרי"]
def paragraph20 : List String := ["לצימרא", "גוונא", "ליתי", "שבעה", "בוני", "דסילקא", "משב", "משארי", "ונישלוקינהו", "בעפרייהו", "וניכול", "ונישתי", "אטרף", "אדרא", "בשיכרא", "או"]
def context70ap1 : List String := ["ענבי", "תאלא", "במים"]
def words : List String := paragraph3 ++ paragraph14 ++ paragraph18 ++ paragraph19 ++ paragraph20

inductive Textile where
  | linen | cotton
  deriving DecidableEq
open Textile
def cloth (summer : Bool) := if summer then linen else cotton
def describe (alternative : Bool) (a b : Nat) := if alternative then b else a
def position (n : Nat) := n % 2

theorem unit (n : Nat) :
    ((words.drop 0).take 3 = ["למורסא", "אנפקא", "דחמרא"]) ∧
    ((n / 4 = 0 ∧ n % 4 = 1 ↔ n = 1) ∧ (n / 4 = 1 ∧ n % 4 = 0 ↔ n=4)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem season (summer : Bool) :
    ((words.drop 16).take 6 = ["בשחקי", "דכיתנא", "בקייטא", "ודעמר", "גופנא", "בסיתוא"] ∧
     (words.drop 22).take 2 = ["ואי", "לא"]) ∧
    ((cloth summer = linen ↔ summer = true) ∧ cloth summer ≠ cloth (!summer)) := by
  refine ⟨by decide, ?_⟩
  cases summer <;> decide

theorem variation (a b : Nat) :
    ((words.drop 27).take 2 = ["ואי", "לא"] ∧
     (words.drop 31).take 2 = ["דזכר", "ונקבה"] ∧
     (words.drop 35).take 1 = ["לאיש"] ∧
     (words.drop 37).take 1 = ["ולאשה"]) ∧
    (describe true a b = describe false b a ∧ (describe true a b = describe false a b ↔ a=b)) := by
  refine ⟨by decide, ?_⟩
  simp [describe, eq_comm]

theorem alternation (n : Nat) :
    ((words.drop 57).take 7 = ["תלתא", "גריבי", "סופלי", "ותלתא", "גריבי", "אטרף", "אדרא"] ∧
     (words.drop 65).take 3 = ["כל", "חד", "לחודיה"] ∧
     (words.drop 78).take 10 = ["מעילוי", "האי", "ולותיב", "עילוי", "האי", "ומעילוי", "האי", "ולותיב", "עילוי", "האי"]) ∧
    (3+3=6 ∧ position (n+2) = position n ∧ position (n+1) ≠ position n) := by
  refine ⟨by decide, ?_⟩
  unfold position
  omega

theorem lastAlternative (a b c d e f g : Nat) :
    ((context70ap1.drop 0).take 3 = ["ענבי", "תאלא", "במים"] ∧
     (words.drop 105).take 2 = ["לצימרא", "גוונא"] ∧
     (words.drop 108).take 5 = ["שבעה", "בוני", "דסילקא", "משב", "משארי"] ∧
     (words.drop 120).take 1 = ["או"]) ∧
    ((0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e ∧ 0<f ∧ 0<g ∧ a+b+c+d+e+f+g = 7) ↔ (a=1 ∧ b=1 ∧ c=1 ∧ d=1 ∧ e=1 ∧ f=1 ∧ g=1)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.UnitsSeasonsAndContrastingLists
