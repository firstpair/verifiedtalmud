import VerifiedTalmud.Catalog
/-! 4a:1–17. After the contrast in wording establishes slaughter, the discussion distinguishes its Passover eater requirement, restrictions on who collects, and the outsider penalty at sprinkling. Assign these objections separate codes. Zero marks the remaining service. This tests the proposed single-source comparisons, with northern location and inner sin offerings raised separately against a two-source argument. Hold the first three kind-intent derivations fixed. The dispensable act of conveying blood is included via the wording for collection. The owner-intent question that follows calls for a further source, as Rav Pinḥas son of Rav Ami proposes. -/
namespace Talmud.WhyTheFourServicesNeedSeparateReadings
open Catalog

def paragraph1 : List String := ["מנלן", "דבעינן", "זביחה", "לשמה", "דאמר", "קרא", "(ויקרא", "ג,", "א)", "ואם", "זבח", "שלמים", "קרבנו", "שתהא", "זביחה", "לשם", "[שלמים]"]
def paragraph2 : List String := ["ודילמא", "היינו", "שמייהו"]
def paragraph3 : List String := ["מדכתיב", "(ויקרא", "ז,", "לג)", "המקריב", "את", "דם", "השלמים", "(ויקרא", "ז,", "יד)", "הזורק", "את", "דם", "השלמים", "ולא", "כתיב", "זבח", "והכא", "כתיב", "זבח", "שמע", "מינה", "שתהא", "זביחה", "לשם", "שלמים"]
def paragraph4 : List String := ["אשכחן", "זביחה", "שאר", "עבודות", "מנלן"]
def paragraph5 : List String := ["וכי", "תימא", "לילף", "מזביחה", "מה", "לזביחה", "שכן", "נפסלה", "שלא", "לשם", "אוכלין", "בפסח"]
def paragraph6 : List String := ["אלא", "אמר", "קרא", "המקריב", "את", "דם", "השלמים", "שתהא", "קבלה", "לשם", "שלמים"]
def paragraph7 : List String := ["ולכתוב", "רחמנא", "בקבלה", "ולילף", "שחיטה", "מינה"]
def paragraph8 : List String := ["משום", "דאיכא", "למיפרך", "מה", "לקבלה", "שכן", "פסולה", "בזר", "ואשה"]
def paragraph9 : List String := ["אשכחן", "שחיטה", "וקבלה", "זריקה", "מנלן"]
def paragraph10 : List String := ["וכי", "תימא", "לילף", "מהני", "מה", "להני", "שכן", "טעונות", "צפון", "וישנן", "בחטאות", "הפנימיות"]
def paragraph11 : List String := ["אלא", "אמר", "קרא", "הזורק", "את", "דם", "השלמים", "שתהא", "זריקה", "לשם", "שלמים"]
def paragraph12 : List String := ["ולכתוב", "רחמנא", "בזריקה", "ולילף", "מינה"]
def paragraph13 : List String := ["משום", "דאיכא", "למיפרך", "מה", "לזריקה", "שכן", "חייב", "עליה", "זר", "מיתה"]
def paragraph14 : List String := ["אשכחן", "כולהו", "הולכה", "מנלן"]
def paragraph15 : List String := ["וכי", "תימא", "לילף", "מכולהו", "מה", "לכולהו", "שכן", "עבודה", "שאי", "אפשר", "לבטלה", "תאמר", "בהולכה", "שאפשר", "לבטלה"]
def paragraph16 : List String := ["אלא", "אמר", "קרא", "(ויקרא", "א,", "יג)", "והקריב", "את", "הכל", "המזבחה", "ואמר", "מר", "זו", "הולכת", "אברים", "לכבש", "ותניא", "(ויקרא", "א,", "ה)", "והקריבו", "זו", "קבלת", "הדם", "ואפיק", "רחמנא", "בלשון", "הולכה", "למימרא", "דהולכה", "לא", "תפקה", "מכלל", "קבלה'"]
def paragraph17 : List String := ["ואשכחן", "שנוי", "קודש", "שנוי", "בעלים", "מנלן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
def context4ap18 : List String := ["אמר", "רב", "פנחס", "בריה", "דרב", "אמי", "אמר", "קרא", "(ויקרא", "ז,", "טו)", "ובשר", "זבח", "תודה", "שלמיו", "שתהא", "זביחה", "לשם", "תודה", "אם", "אינו", "ענין", "לשינוי", "קודש", "דנפקא", "לן", "מהתם", "תנהו", "ענין", "לשינוי", "בעלים"]
inductive Service where
  | slaughter | collection | sprinkling | conveyance
  deriving DecidableEq
def exceptional : Service → Nat
  | .slaughter => 1
  | .collection => 2
  | .sprinkling => 3
  | .conveyance => 0
def indispensable (s : Service) := exceptional s != 0
def indicated (s : Service) (readConveyance : Bool) := indispensable s || readConveyance
def inPassage (p : Person) : Bool :=
  if p = «rav-pinehas-b-rav-ami» then decide ((context4ap18.drop 1).take 5 = ["רב", "פנחס", "בריה", "דרב", "אמי"]) else
  false

theorem textualCase (s t : Service) :
    ((words.drop 13).take 4 = ["שתהא", "זביחה", "לשם", "[שלמים]"] ∧
     (words.drop 17).take 3 = ["ודילמא", "היינו", "שמייהו"] ∧
     (words.drop 38).take 3 = ["והכא", "כתיב", "זבח"] ∧
     (words.drop 49).take 3 = ["שאר", "עבודות", "מנלן"] ∧
     (words.drop 58).take 6 = ["שכן", "נפסלה", "שלא", "לשם", "אוכלין", "בפסח"] ∧
     (words.drop 71).take 4 = ["שתהא", "קבלה", "לשם", "שלמים"] ∧
     (words.drop 78).take 3 = ["ולילף", "שחיטה", "מינה"] ∧
     (words.drop 86).take 4 = ["שכן", "פסולה", "בזר", "ואשה"] ∧
     (words.drop 93).take 2 = ["זריקה", "מנלן"] ∧
     (words.drop 102).take 5 = ["טעונות", "צפון", "וישנן", "בחטאות", "הפנימיות"] ∧
     (words.drop 114).take 4 = ["שתהא", "זריקה", "לשם", "שלמים"] ∧
     (words.drop 121).take 2 = ["ולילף", "מינה"] ∧
     (words.drop 128).take 5 = ["שכן", "חייב", "עליה", "זר", "מיתה"]) ∧
    (exceptional s = exceptional t ↔ s = t) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence (s : Service) :
    (inPassage «rav-pinehas-b-rav-ami» = true ∧
     (words.drop 135).take 2 = ["הולכה", "מנלן"] ∧
     (words.drop 144).take 8 = ["עבודה", "שאי", "אפשר", "לבטלה", "תאמר", "בהולכה", "שאפשר", "לבטלה"] ∧
     (words.drop 172).take 4 = ["והקריבו", "זו", "קבלת", "הדם"] ∧
     (words.drop 178).take 2 = ["בלשון", "הולכה"] ∧
     (words.drop 189).take 3 = ["שנוי", "בעלים", "מנלן"]) ∧
    (((context4ap18.drop 19).take 12 = ["אם", "אינו", "ענין", "לשינוי", "קודש", "דנפקא", "לן", "מהתם", "תנהו", "ענין", "לשינוי", "בעלים"]) ∧ ((indicated s false ≠ indicated s true ↔ s = .conveyance) ∧ indicated s true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhyTheFourServicesNeedSeparateReadings
