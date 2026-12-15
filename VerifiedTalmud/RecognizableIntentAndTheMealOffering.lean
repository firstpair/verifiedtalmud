import VerifiedTalmud.Catalog
/-! 4a:1–2. The first flag says the intent is wrong, the second that it is recognizable from the act; only an unrecognizable wrong intent disqualifies. Rabbi Shimon is the Tanna shimon-bar-yochai. “This is the law of the meal offering” does not say “sacrifice”, so improper intent does not disqualify. The first flag says it is a meal offering, the second that “sacrifice” is written of it. -/
namespace Talmud.RecognizableIntentAndTheMealOffering
open Catalog

def paragraph1 : List String := ["מה", "לי", "א\"ר", "שמעון", "טעמא", "דר'", "שמעון", "משום", "מחשבה", "דמינכרא", "לא", "פסלה", "והא", "מחשבה", "דמינכרא", "הוא"]
def paragraph2 : List String := ["או", "דילמא", "טעמא", "דר\"ש", "משום", "דכתיב", "(ויקרא", "ו,", "ז)", "וזאת", "תורת", "המנחה", "וזבח", "לא", "כתיב", "אמר", "ליה", "כלום", "הגענו", "לסוף", "דעתו", "של", "ר\"ש"]

def words : List String := paragraph1 ++ paragraph2
abbrev disqualifies (wrongIntent recognizable : Bool) : Bool := wrongIntent && !recognizable
abbrev validAnyIntent (mealOffering zevachWritten : Bool) : Bool := mealOffering && !zevachWritten

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 3 = ["טעמא", "דר'", "שמעון"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 5 = ["משום", "מחשבה", "דמינכרא", "לא", "פסלה"]) ∧
    (disqualifies true false = true ∧ disqualifies w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 25).take 6 = ["וזאת", "תורת", "המנחה", "וזבח", "לא", "כתיב"]) ∧
    (validAnyIntent true false = true ∧ validAnyIntent m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RecognizableIntentAndTheMealOffering
