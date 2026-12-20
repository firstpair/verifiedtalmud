import VerifiedTalmud.Catalog
/-! 54b:16. Each bit denotes permission. On his reading the list records leniencies of the Ninth of Av such as work where customary. Determine exactly when unequal permissions go unlisted. Use Rabbi Elazar’s restriction and the baraita’s permission for face, hands and feet. They give opposite permissions in precisely the direction Rav Pappa omits from the list. -/
namespace Talmud.TheDirectionOfTheFastComparison
open Catalog

def words : List String := ["א\"ר", "פפא"]
def context54bp14 : List String := ["מסייע", "לרבי", "אלעזר", "דא\"ר", "אלעזר", "אסור", "לו", "לאדם", "שיושיט", "אצבעו", "במים", "בתשעה", "באב", "כדרך", "שאסור", "להושיט", "אצבעו", "ביום", "הכיפורים"]
def context54bp15 : List String := ["מיתיבי", "אין", "בין", "תשעה", "באב", "לתענית", "ציבור", "אלא", "שזה", "אסור", "בעשיית", "מלאכה", "וזה", "מותר", "בעשיית", "מלאכה", "במקום", "שנהגו", "הא", "לכל", "דבריהם", "זה", "וזה", "שוין", "ואילו", "גבי", "תענית", "ציבור", "תניא", "כשאמרו", "אסור", "ברחיצה", "לא", "אמרו", "אלא", "כל", "גופו", "אבל", "פניו", "ידיו", "ורגליו", "לא"]
def context55ap1 : List String := ["תנא", "קולי", "קולי", "קתני:"]


def listed (ninth communal : Bool) := ninth && !communal

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 1 = ["פפא"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context54bp14.drop 1).take 2 = ["לרבי", "אלעזר"]) else
  false

theorem omittedDifference (n c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context54bp15.drop 7).take 9 = ["אלא", "שזה", "אסור", "בעשיית", "מלאכה", "וזה", "מותר", "בעשיית", "מלאכה"] ∧
     (context55ap1.drop 0).take 4 = ["תנא", "קולי", "קולי", "קתני:"] ∧
     (words.drop 0).take 2 = ["א\"ר", "פפא"]) ∧
    ((n ≠ c ∧ listed n c = false) ↔ n = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases c <;> decide

theorem washing :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-pappa» = true ∧
     (context54bp15.drop 37).take 5 = ["אבל", "פניו", "ידיו", "ורגליו", "לא"] ∧
     (context55ap1.drop 0).take 4 = ["תנא", "קולי", "קולי", "קתני:"] ∧
     (words.drop 1).take 1 = ["פפא"]) ∧
    (listed false true = listed false false ∧ listed true false ≠ listed false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDirectionOfTheFastComparison
