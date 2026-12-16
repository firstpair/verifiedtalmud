import VerifiedTalmud.Catalog
/-! 105b:2–3. A single ride contradicts the assertion that the animal was solely for burdens, but is consistent with an occasional ride. Treat the final reply as asserting customary riding. This excludes the burdens-only and merely occasional accounts together. -/
namespace Talmud.BalaamsTwoRetreatsAboutTheDonkey
open Catalog

def paragraph2 : List String := ["(במדבר", "כד,", "טז)", "ויודע", "דעת", "עליון", "השתא", "דעת", "בהמתו", "לא", "הוה", "ידע", "דעת", "עליון", "הוה", "ידע", "מאי", "דעת", "בהמתו", "דאמרי", "ליה", "מאי", "טעמא", "לא", "רכבת", "סוסיא", "אמר", "להו", "שדאי", "להו", "ברטיבא"]
def paragraph3 : List String := ["אמרה", "ליה", "הלא", "אנכי", "אתונך", "לטעינא", "בעלמא", "אשר", "רכבת", "עלי", "אקראי", "בעלמא", "מעודך", "עד", "היום", "הזה"]

def words : List String := paragraph2 ++ paragraph3
abbrev account142 (burdensOnly occasional ridden regular : Bool) := !(burdensOnly && ridden) && !(occasional && regular)

theorem textualCase  :
    ((words.drop 6).take 6 = ["השתא", "דעת", "בהמתו", "לא", "הוה", "ידע"] ∧
     (words.drop 36).take 5 = ["לטעינא", "בעלמא", "אשר", "רכבת", "עלי"]) ∧
    (account142 true false true false = false ∧ account142 false true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b o : Bool) :
    ((words.drop 41).take 6 = ["אקראי", "בעלמא", "מעודך", "עד", "היום", "הזה"]) ∧
    (account142 b o true true = true ↔ b = false ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases o <;> decide

end Talmud.BalaamsTwoRetreatsAboutTheDonkey
