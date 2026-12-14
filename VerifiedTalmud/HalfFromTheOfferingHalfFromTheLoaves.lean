import VerifiedTalmud.Catalog
/-! 15a:13–15. He does not ask whether the thanks offering itself becomes piggul: it does not even with intent entirely about the loaves. Here ר"א asks Rav, so he is Rabbi Elazar ben Pedat. The loaves are piggul and the thanks offering is not. -/
namespace Talmud.HalfFromTheOfferingHalfFromTheLoaves
open Catalog

def paragraph13 : List String := ["בעא", "מיניה", "ר\"א", "מרב", "השוחט", "את", "התודה", "לאכול", "כזית", "ממנה", "ומלחמה", "למחר", "מהו", "לאיפגולי", "תודה", "לא", "מיבעיא", "לי", "השתא", "כולו", "מלחמה", "לא", "מיפגלא", "ממנה", "ומלחמה", "מיבעיא"]
def paragraph14 : List String := ["כי", "קא", "מיבעיא", "לי", "לאיפגולי", "לחם", "מי", "מצטרפה", "תודה", "לאיפגולי", "ללחם", "או", "לא"]
def paragraph15 : List String := ["אמר", "ליה", "אף", "בזו", "הלחם", "מפוגל", "והתודה", "אינה", "מפוגלת", "ואמאי", "לימא", "קל", "וחומר", "ומה", "(תודה)", "המפגל", "אין", "מתפגל", "הבא", "לפגל", "ולא", "פיגל", "אינו", "דין", "שלא", "יתפגל"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev piggulOf (isLoaves combinedIntent : Bool) : Bool := isLoaves && combinedIntent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["ר\"א"]) else
  if p = «rav» then decide ((words.drop 3).take 1 = ["מרב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 5 = ["לאיפגולי", "תודה", "לא", "מיבעיא", "לי"]) ∧
    (piggulOf false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 41).take 7 = ["אף", "בזו", "הלחם", "מפוגל", "והתודה", "אינה", "מפוגלת"]) ∧
    (piggulOf true true = true ∧ piggulOf false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfFromTheOfferingHalfFromTheLoaves
