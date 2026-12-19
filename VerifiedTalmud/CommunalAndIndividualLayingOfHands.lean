import VerifiedTalmud.Catalog
/-! 92b:10–21. In Ravina’s discussion of Rabbi Shimon take the two traditional places as filled. That prevents the proposed addition of communal peace offerings. The verse identifies the disputed type by its known transgression. A count alone supplies no such identification. Keep the three mishna exceptions even after the analogies fail on libations and waving. The continuation uses the repeated possessive for the individual’s own offering and includes each co-owner. Assume an eligible Israelite owner when the last flag holds. -/
namespace Talmud.CommunalAndIndividualLayingOfHands
open Catalog

def paragraph10 : List String := ["ולרבינא", "דאמר", "גמירי", "שתי", "סמיכות", "בציבור", "קראי", "למה", "לי"]
def paragraph11 : List String := ["איצטריך", "הלכתא", "ואיצטריך", "קראי"]
def paragraph12 : List String := ["דאי", "מקרא", "הוה", "אמינא", "זבחי", "שלמי", "ציבור"]
def paragraph13 : List String := ["כי", "קשיא", "אמתניתין", "דהך", "פירקא", "דכל", "המנחות", "באות", "אמר", "ר'", "שמעון", "שלשה", "מינין", "טעונין", "שלש", "מצות"]
def paragraph14 : List String := ["ליתי", "בקל", "וחומר", "ויהו", "זבחי", "שלמי", "ציבור", "טעונין", "סמיכה", "מקל", "וחומר", "מה", "שלמי", "יחיד", "שאין", "טעונין", "תנופה", "חיים", "טעונין", "סמיכה", "חיים", "וכו'", "איצטריך", "הלכתא"]
def paragraph15 : List String := ["ואי", "מהלכתא", "(הוה", "אמינא)", "לא", "ידעינן", "הי", "נינהו", "קמשמע", "לן", "דומיא", "דשעיר", "נשיא", "דמכפר", "על", "עבירות", "מצוה", "ידועה:"]
def paragraph16 : List String := ["כל", "קרבנות", "היחיד", "טעונין", "סמיכה", "חוץ", "מבכור", "ומעשר", "ופסח:"]
def paragraph17 : List String := ["תנו", "רבנן", "(ויקרא", "א,", "ג)", "קרבנו", "ולא", "הבכור", "שיכול", "והלא", "דין", "הוא", "ומה", "שלמים", "שאין", "קדושתן", "מרחם", "טעונין", "סמיכה", "בכור", "שקדושתו", "מרחם", "אינו", "דין", "שטעון", "סמיכה", "תלמוד", "לומר", "קרבנו", "ולא", "הבכור"]
def paragraph18 : List String := ["קרבנו", "ולא", "מעשר", "שיכול", "והלא", "דין", "הוא", "ומה", "שלמים", "שאין", "מקדשין", "לפניהם", "ולאחריהם", "טעונין", "סמיכה", "מעשר", "שמקדש", "לפניו", "ולאחריו", "אינו", "דין", "שטעון", "סמיכה", "תלמוד", "לומר", "קרבנו", "ולא", "מעשר"]
def paragraph19 : List String := ["קרבנו", "ולא", "פסח", "שיכול", "והלא", "דין", "הוא", "ומה", "שלמים", "שאינו", "בעמוד", "והבא", "טעונין", "סמיכה", "פסח", "שהוא", "בעמוד", "והבא", "אינו", "דין", "שטעון", "סמיכה", "תלמוד", "לומר", "קרבנו", "ולא", "פסח"]
def paragraph20 : List String := ["איכא", "למיפרך", "מה", "לשלמים", "שכן", "טעונין", "נסכים", "ותנופת", "חזה", "ושוק", "קראי", "אסמכתא", "בעלמא"]
def paragraph21 : List String := ["אלא"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
def context92bp10 : List String := ["ולרבינא", "דאמר", "גמירי", "שתי", "סמיכות", "בציבור", "קראי", "למה", "לי"]
def context92bp13 : List String := ["כי", "קשיא", "אמתניתין", "דהך", "פירקא", "דכל", "המנחות", "באות", "אמר", "ר'", "שמעון", "שלשה", "מינין", "טעונין", "שלש", "מצות"]
def context93ap1 : List String := ["קראי", "למה", "לי", "קרבנו", "ולא", "קרבן", "חבירו", "קרבנו", "ולא", "קרבן", "עובד", "כוכבים", "קרבנו", "לרבות", "כל", "בעלי", "קרבן", "לסמיכה:"]
def fits (fixed known extra : Bool) := (!fixed || !extra) && known
def ordinarilyRequired (first tithe passover owner : Bool) :=
  owner && !(first || tithe || passover)
def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((context92bp10.drop 0).take 1 = ["ולרבינא"]) else
  if p = «shimon-bar-yochai» then decide ((context92bp13.drop 9).take 2 = ["ר'", "שמעון"]) else
  false

theorem textualCase (k e : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 4 = ["גמירי", "שתי", "סמיכות", "בציבור"] ∧
     (words.drop 9).take 4 = ["איצטריך", "הלכתא", "ואיצטריך", "קראי"] ∧
     (words.drop 15).take 5 = ["הוה", "אמינא", "זבחי", "שלמי", "ציבור"] ∧
     (words.drop 31).take 5 = ["שלשה", "מינין", "טעונין", "שלש", "מצות"] ∧
     (words.drop 47).take 3 = ["מה", "שלמי", "יחיד"] ∧
     (words.drop 73).take 5 = ["דמכפר", "על", "עבירות", "מצוה", "ידועה:"]) ∧
    (fits true k e = true ↔ k = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases e <;> decide

theorem consequence (a b c : Bool) :
    ((words.drop 83).take 4 = ["חוץ", "מבכור", "ומעשר", "ופסח:"] ∧
     (words.drop 92).take 3 = ["קרבנו", "ולא", "הבכור"] ∧
     (words.drop 118).take 3 = ["קרבנו", "ולא", "מעשר"] ∧
     (words.drop 146).take 3 = ["קרבנו", "ולא", "פסח"] ∧
     (words.drop 183).take 3 = ["קראי", "אסמכתא", "בעלמא"] ∧
     (words.drop 186).take 1 = ["אלא"]) ∧
    (((context93ap1.drop 12).take 6 = ["קרבנו", "לרבות", "כל", "בעלי", "קרבן", "לסמיכה:"]) ∧ (ordinarilyRequired a b c true = true ↔ a = false ∧ b = false ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.CommunalAndIndividualLayingOfHands
