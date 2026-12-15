import VerifiedTalmud.Catalog
/-! 131b:16–17. Under Rabbi Eliezer’s analogy take daytime as shared. Compare the separate features of remembrance and release. Record remembrance for Rosh HaShana and release of servants and fields for the Jubilee. Test only the objections raised here. -/
namespace Talmud.TwoShofarPrecedentsAndTheirLimits
open Catalog

def paragraph16 : List String := ["ורבנן", "ההוא", "מיבעי", "ליה", "ביום", "ולא", "בלילה", "ור\"א", "ביום", "ולא", "בלילה", "מנא", "ליה", "נפקא", "ליה", "(ויקרא", "כה,", "ט)", "מביום", "הכפורים", "תעבירו", "שופר", "בכל", "ארצכם", "וגמרי", "מהדדי"]
def paragraph17 : List String := ["וליכתוב", "רחמנא", "בשופר", "וליתו", "הנך", "וליגמרו", "מיניה", "מתקיעת", "שופר", "דראש", "השנה", "ליכא", "למיגמר", "שכן", "מכנסת", "זכרונות", "של", "ישראל", "לאביהן", "שבשמים", "מתקיעות", "[שופר]", "דיוה\"כ", "ליכא", "למיגמרי", "דאמר", "מר", "תקעו", "ב\"ד", "שופר", "נפטרו", "עבדים", "לבתיהם", "ושדות", "חוזרות", "לבעליהן:"]

def words : List String := paragraph16 ++ paragraph17
inductive Occasion where | newYear | jubilee deriving DecidableEq
abbrev daytime (_o : Occasion) := true
abbrev special : Occasion → Bool × Bool
  | .newYear => (true,false)
  | .jubilee => (false,true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 1 = ["ור\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 3 = ["ביום", "ולא", "בלילה"] ∧
     (words.drop 18).take 8 = ["מביום", "הכפורים", "תעבירו", "שופר", "בכל", "ארצכם", "וגמרי", "מהדדי"]) ∧
    (daytime .newYear = daytime .jubilee ∧ special .newYear ≠ special .jubilee) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Occasion) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 39).take 7 = ["שכן", "מכנסת", "זכרונות", "של", "ישראל", "לאביהן", "שבשמים"] ∧
     (words.drop 56).take 6 = ["נפטרו", "עבדים", "לבתיהם", "ושדות", "חוזרות", "לבעליהן:"]) ∧
    (special o ≠ (false,false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TwoShofarPrecedentsAndTheirLimits
