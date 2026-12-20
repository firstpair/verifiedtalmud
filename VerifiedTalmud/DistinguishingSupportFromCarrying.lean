import VerifiedTalmud.Catalog
/-! 128b:8, 128b:12, 128b:18–19. Follow Abaye’s explanation of the apparent conflict between the two clauses. Model the exceptional bird by the tendency to lift itself, turning the assistance into carrying. In the separate account attributed to Abaye, the concern presupposes both freedom to move and contact with the ground. Test the logical effect of excluding either condition. The extra clause introduces the lamp and oil illustrations, with the lamp clarified in the following paragraph. For the oil encode palm, hair, vessel in order, deferring the last until both capacities fail. -/
namespace Talmud.DistinguishingSupportFromCarrying
open Catalog

def paragraph8 : List String := ["תרנגולת", "שברחה", "וכו':", "דוחין", "אין", "מדדין", "לא", "תנינא", "להא", "דת\"ר", "מדדין", "בהמה", "חיה", "ועוף", "בחצר", "אבל", "לא", "את", "התרנגולת"]
def paragraph12 : List String := ["אמר", "אביי", "האי", "מאן", "דשחיט", "תרנגולת", "לכבשינהו", "לכרעיה", "בארעא", "אי", "נמי", "נידל", "להו", "מידל", "דדילמא", "מנח", "להו", "לטופריה", "בארעא", "ועקר", "להו", "לסימנים:"]
def paragraph18 : List String := ["מילדין", "את", "האשה", "וכו':", "מכדי", "תנא", "ליה", "מילדין", "את", "האשה", "וקורין", "לה", "חכמה", "ממקום", "למקום", "ומחללין", "עליה", "את", "השבת", "לאתויי", "מאי"]
def paragraph19 : List String := ["לאתויי", "הא", "דתנו", "רבנן", "אם", "היתה", "צריכה", "לנר", "חבירתה", "מדלקת", "לה", "את", "הנר", "ואם", "היתה", "צריכה", "לשמן", "חבירתה", "מביאה", "לה", "שמן", "ביד", "ואם", "אינו", "ספק", "ביד", "מביאה", "בשערה", "ואם", "אינו", "ספק", "בשערה", "מביאה", "לה", "בכלי"]
def context128bp9 : List String := ["תרנגולת", "מאי", "טעמא", "לא", "אמר", "אביי", "משום", "דמקפיא", "נפשה"]
def context128bp11 : List String := ["הא", "גופא", "קשיא", "אמרת", "אין", "עוקרין", "אבל", "דדויי", "מדדינן", "הדר", "אמרת", "דוחין", "אין", "מדדין", "לא", "אמר", "אביי", "סיפא", "אתאן", "לתרנגולת"]
def context128bp20 : List String := ["אמר", "מר", "אם", "היתה", "צריכה", "לנר", "חבירתה", "מדלקת", "לה", "את", "הנר", "פשיטא", "לא", "צריכא", "בסומא", "מהו", "דתימא", "כיון", "דלא", "חזיא", "אסור", "קא", "משמע", "לן", "איתובי", "מיתבא", "דעתה", "סברא", "אי", "איכא", "מידי", "חזיא", "חבירתא", "ועבדה", "לי:"]
def words : List String := paragraph8 ++ paragraph12 ++ paragraph18 ++ paragraph19

def permitted (hen support : Bool) := !(hen && support)
def methodFor (amount palm hair : Nat) : Nat :=
  if amount ≤ palm then 0 else if amount ≤ hair then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 19).take 2 = ["אמר", "אביי"]) else
  false

theorem walkOrPush (h : Bool) :
    (inPassage «abaye» = true ∧
     (context128bp9.drop 6).take 3 = ["משום", "דמקפיא", "נפשה"] ∧
     (context128bp11.drop 17).take 3 = ["סיפא", "אתאן", "לתרנגולת"] ∧
     (words.drop 3).take 4 = ["דוחין", "אין", "מדדין", "לא"] ∧
     (words.drop 15).take 4 = ["אבל", "לא", "את", "התרנגולת"]) ∧
    (permitted h true ≠ permitted h false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem groundContact (free contact : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 25).take 3 = ["לכבשינהו", "לכרעיה", "בארעא"] ∧
     (words.drop 28).take 5 = ["אי", "נמי", "נידל", "להו", "מידל"]) ∧
    ((free && contact) = false ↔ free = false ∨ contact = false) := by
  refine ⟨by decide, ?_⟩
  cases free <;> cases contact <;> decide

theorem orderedAlternatives (n p h : Nat) :
    ((context128bp20.drop 12).take 3 = ["לא", "צריכא", "בסומא"] ∧
     (words.drop 56).take 6 = ["ומחללין", "עליה", "את", "השבת", "לאתויי", "מאי"] ∧
     (words.drop 84).take 13 = ["ואם", "אינו", "ספק", "ביד", "מביאה", "בשערה", "ואם", "אינו", "ספק", "בשערה", "מביאה", "לה", "בכלי"]) ∧
    (methodFor n p h = 2 ↔ p < n ∧ h < n) := by
  refine ⟨by decide, ?_⟩
  unfold methodFor
  by_cases a : n ≤ p <;> by_cases b : n ≤ h <;> simp [a,b] <;> omega

end Talmud.DistinguishingSupportFromCarrying
