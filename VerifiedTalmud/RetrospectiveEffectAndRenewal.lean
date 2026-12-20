import VerifiedTalmud.Catalog
/-! 35b:8, 35b:17. In the argument invoking Elijah hypothetically, take the outcome as subsequently establishing no viable offspring. Compare retrospective effectiveness for Rabbi Yoḥanan with rejection of that inference by Reish Lakish. In this version of the exchange, when the result is known, repeating the act after pregnancy suffices on either view. The other version reverses the direction of the objection. -/
namespace Talmud.RetrospectiveEffectAndRenewal
open Catalog

def paragraph8 : List String := ["במאי", "קמפלגי", "איבעית", "אימא", "קרא", "ואיבעית", "אימא", "סברא"]
def paragraph17 : List String := ["אלא", "לדידך", "דאמרת", "חליצת", "מעוברת", "לא", "שמה", "חליצה", "וביאת", "מעוברת", "לא", "שמה", "ביאה", "יחזור", "ויבעול", "ויקיים", "מיבעי", "ליה", "מאי", "יקיים", "יחזור", "ויבעול", "ויקיים", "דלא", "סגי"]
def context35bp7 : List String := ["ר'", "יוחנן", "אמר", "א\"צ", "חליצה", "מן", "האחין", "חליצת", "מעוברת", "שמה", "חליצה", "וביאת", "מעוברת", "שמה", "ביאה", "ור\"ל", "אמר", "צריכה", "חליצה", "מן", "האחין", "חליצת", "מעוברת", "לא", "שמה", "חליצה", "וביאת", "מעוברת", "לא", "שמה", "ביאה"]
def context35bp9 : List String := ["איבעית", "אימא", "סברא", "רבי", "יוחנן", "סבר", "אם", "יבא", "אליהו", "ויאמר", "דהא", "דאיעברא", "מפולי", "מפלה", "מי", "לאו", "בת", "חליצה", "ויבום", "היא", "השתא", "נמי", "תגלי", "מילתא", "למפרע"]
def context35bp16 : List String := ["איתיביה", "רבי", "יוחנן", "לר\"ל", "אין", "הולד", "של", "קיימא", "יקיים", "בשלמא", "לדידי", "דאמינא", "חליצת", "מעוברת", "שמה", "חליצה", "וביאת", "מעוברת", "שמה", "ביאה", "משום", "הכי", "קתני", "יקיים"]
def context35bp18 : List String := ["איכא", "דאמרי", "איתיביה", "ר\"ל", "לרבי", "יוחנן", "אין", "הולד", "של", "קיימא", "יקיים", "בשלמא", "לדידי", "דאמינא", "חליצת", "מעוברת", "לא", "שמה", "חליצה", "וביאת", "מעוברת", "לא", "שמה", "ביאה", "היינו", "דקתני", "יקיים", "יחזור", "ויבעול", "ויקיים", "דלא", "סגי", "בלאו", "הכי"]
def words : List String := paragraph8 ++ paragraph17

def stands (endedPregnancy retroactive repeated : Bool) :=
  endedPregnancy && (retroactive || repeated)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context35bp7.drop 1).take 2 = ["יוחנן", "אמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context35bp7.drop 15).take 1 = ["ור\"ל"]) else
  if p = «elijah» then decide ((context35bp9.drop 6).take 3 = ["אם", "יבא", "אליהו"]) else
  false

theorem reasoningFromHindsight (outcome : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 2).take 6 = ["איבעית", "אימא", "קרא", "ואיבעית", "אימא", "סברא"]) ∧
    (stands outcome true false ≠ stands outcome false false ↔ outcome = true) := by
  refine ⟨by decide, ?_⟩
  cases outcome <;> decide

theorem readingMayKeep (a repeated : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context35bp16.drop 4).take 5 = ["אין", "הולד", "של", "קיימא", "יקיים"] ∧
     (context35bp18.drop 0).take 2 = ["איכא", "דאמרי"] ∧
     (words.drop 26).take 5 = ["מאי", "יקיים", "יחזור", "ויבעול", "ויקיים"]) ∧
    (stands true a repeated = stands true (!a) repeated ↔ repeated = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases repeated <;> decide

end Talmud.RetrospectiveEffectAndRenewal
