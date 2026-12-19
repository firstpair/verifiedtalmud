import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 52a:11–14. Rabbi Yitzhak bar bar Ḥana first offers hidden decay as an explanation. For the alternative of an ox-strength cover damaged by camels, compare the two proposed expectations. The objection continues on 52b:1–2. Even a cover originally adequate for both animals can fail through concealed rot. So observed failure alone leaves the occasional-camel case undecided. -/
namespace Talmud.RotInsideThePitCover
open Catalog

def paragraph11 : List String := ["כסהו", "כראוי", "ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "פטור:", "כיון", "דכסהו", "כראוי", "היכי", "נפל", "אמר", "ר'", "יצחק", "בר", "בר", "חנה", "שהתליע", "מתוכו"]
def paragraph12 : List String := ["איבעיא", "להו", "כסהו", "כסוי", "שיכול", "לעמוד", "לפני", "שוורים", "ואין", "יכול", "לעמוד", "בפני", "גמלים", "ואתו", "גמלים", "וארעוה", "ואתו", "שוורים", "ונפלי", "ביה", "מאי", "אמרי", "היכי", "דמי", "אי", "דשכיחי", "גמלים", "פושע", "הוא", "ואי", "דלא", "שכיחי", "גמלים", "אנוס", "הוא"]
def paragraph13 : List String := ["לא", "צריכא", "דאתו", "לפרקים", "מי", "אמרינן", "כיון", "דאתיין", "לפרקים", "פושע", "הוא", "דאיבעי", "ליה", "אסוקי", "אדעתיה", "או", "דלמא", "כיון", "דהשתא", "מיהת", "ליכא", "אנוס", "הוא"]
def paragraph14 : List String := ["ת\"ש", "כסהו", "כראוי", "ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "פטור", "ה\"ד", "אילימא", "כראוי", "לשוורים", "וכראוי", "לגמלים", "היכי", "נפול", "אלא", "לאו", "כראוי", "לשוורים"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
def context52ap11 : List String := ["כסהו", "כראוי", "ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "פטור:", "כיון", "דכסהו", "כראוי", "היכי", "נפל", "אמר", "ר'", "יצחק", "בר", "בר", "חנה", "שהתליע", "מתוכו"]
def context52bp1 : List String := ["ולא", "כראוי", "לגמלים", "ואי", "דשכיחי", "גמלים", "אמאי", "פטור", "פושע", "הוא", "ואי", "דלא", "שכיחי", "גמלים", "פשיטא", "אנוס", "הוא", "אלא", "לאו", "דאתיין", "לפרקים", "ואתו", "גמלים", "וארעוה", "ואתו", "שוורים", "ונפלו", "ביה", "וקתני", "פטור", "אלמא", "כיון", "דהשתא", "ליכא", "אנוס", "הוא"]
def context52bp2 : List String := ["אמרי", "לא", "לעולם", "כראוי", "לשוורים", "וכראוי", "לגמלים", "ודקא", "קשיא", "לך", "היכי", "נפול", "א\"ר", "יצחק", "בר", "בר", "חנה", "שהתליע", "מתוכו"]
inductive Visits where
  | usual | occasional | absent
  deriving DecidableEq
def negligent (anticipate : Bool) : Visits → Bool
  | .usual => true
  | .occasional => anticipate
  | .absent => false
def falls (hiddenRot camelsPassed strongEnough : Bool) :=
  hiddenRot || (camelsPassed && !strongEnough)
def inPassage (p : Person) : Bool :=
  if p = «yitzhak-bar-bar-hana» then decide ((context52ap11.drop 15).take 5 = ["ר'", "יצחק", "בר", "בר", "חנה"]) else
  false

theorem textualCase (v : Visits) :
    (inPassage «yitzhak-bar-bar-hana» = true ∧
     (words.drop 0).take 4 = ["כסהו", "כראוי", "ונפל", "לתוכו"] ∧
     (words.drop 20).take 2 = ["שהתליע", "מתוכו"] ∧
     (words.drop 26).take 9 = ["שיכול", "לעמוד", "לפני", "שוורים", "ואין", "יכול", "לעמוד", "בפני", "גמלים"] ∧
     (words.drop 49).take 2 = ["פושע", "הוא"] ∧
     (words.drop 55).take 2 = ["אנוס", "הוא"] ∧
     (words.drop 59).take 2 = ["דאתו", "לפרקים"]) ∧
    (((context52bp1.drop 17).take 4 = ["אלא", "לאו", "דאתיין", "לפרקים"] ∧ (context52bp2.drop 2).take 5 = ["לעולם", "כראוי", "לשוורים", "וכראוי", "לגמלים"]) ∧ (negligent true v ≠ negligent false v ↔ v = .occasional)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (rot passed : Bool) :
    (inPassage «yitzhak-bar-bar-hana» = true ∧
     (words.drop 80).take 3 = ["ת\"ש", "כסהו", "כראוי"] ∧
     (words.drop 91).take 7 = ["אילימא", "כראוי", "לשוורים", "וכראוי", "לגמלים", "היכי", "נפול"] ∧
     (words.drop 98).take 4 = ["אלא", "לאו", "כראוי", "לשוורים"]) ∧
    (((context52bp1.drop 17).take 4 = ["אלא", "לאו", "דאתיין", "לפרקים"] ∧ (context52bp2.drop 2).take 5 = ["לעולם", "כראוי", "לשוורים", "וכראוי", "לגמלים"]) ∧ ((falls rot passed true = true ↔ rot = true) ∧ falls false true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases rot <;> cases passed <;> decide

end Talmud.RotInsideThePitCover
