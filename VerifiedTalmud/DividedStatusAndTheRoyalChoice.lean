import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 88b:1, 88b:2, 88b:6, 88b:7–8. Track the two marriage options as presented in the schools’ argument invoking Isaiah. Workdays do not change either underlying status. Both options are blocked precisely when both statuses coexist. Beit Hillel adopts Beit Shammai’s remedy of full release with a debt for the other half. Express a valuation in two equal units. A note equal to the full valuation less the free half exactly balances that half. For a single animal compare no instruction with explicitly requesting the usual kind. The difference is confined to the alternate kind, in either direction. Rabban Gamliel’s application to a king and queen assumes indifference to the choice. Compare one animal with two, without positing valid registration on both. -/
namespace Talmud.DividedStatusAndTheRoyalChoice
open Catalog

def paragraph1 : List String := ["תקנתם", "את", "רבו", "ואת", "עצמו", "לא", "תקנתם", "לישא", "שפחה", "אינו", "יכול", "שכבר", "חציו", "בן", "חורין", "לישא", "בת", "חורין", "אינו", "יכול", "שעדיין", "חציו", "עבד", "יבטל", "והלא", "לא", "נברא", "העולם", "אלא", "לפריה", "ורביה", "שנאמר", "(ישעיהו", "מה,", "יח)", "לא", "תוהו", "בראה", "(אלא)", "לשבת", "יצרה", "אלא", "מפני", "תיקון", "העולם", "כופין", "את", "רבו", "ועושה", "אותו", "בן", "חורין", "וכותב", "שטר", "על", "חצי", "דמיו"]
def paragraph2 : List String := ["וחזרו", "בית", "הילל", "להורות", "כבית", "שמאי:"]
def paragraph6 : List String := ["גמ׳", "פשיטא", "שחט", "גדי", "יאכל", "אע\"ג", "דרגיל", "בטלה", "שחט", "טלה", "יאכל", "אף", "על", "גב", "דרגיל", "בגדי"]
def paragraph7 : List String := ["שחט", "גדי", "וטלה", "יאכל", "מן", "הראשון", "והא", "תניא", "אין", "נמנין", "על", "שני", "פסחים", "כאחד"]
def paragraph8 : List String := ["מתניתין", "במלך", "ומלכה"]
def context88ap18 : List String := ["לא", "קשיא", "כאן", "כמשנה", "ראשונה", "כאן", "כמשנה", "אחרונה", "דתנן", "מי", "שחציו", "עבד", "וחציו", "בן", "חורין", "עובד", "את", "רבו", "יום", "אחד", "ואת", "עצמו", "יום", "אחד", "דברי", "בית", "הלל", "בית", "שמאי", "אומרים"]
def context88bp3 : List String := ["מתני׳", "האומר", "לעבדו", "צא", "ושחוט", "עלי", "את", "הפסח", "שחט", "גדי", "יאכל", "שחט", "טלה", "יאכל", "שחט", "גדי", "וטלה", "יאכל", "מן", "הראשון"]
def context88bp10 : List String := ["באו", "ושאלו", "את", "ר\"ג", "אמר", "להם", "מלכה", "ומלך", "דדעתן", "קלה", "עליהן", "יאכלו", "מן", "הראשון", "אנן", "לא", "נאכל", "לא", "מן", "הראשון", "ולא", "מן", "השני"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph6 ++ paragraph7 ++ paragraph8

def available (freePart slavePart : Bool) := (!freePart, !slavePart)
def acceptable (specified customary : Bool) := !specified || customary
def firstSuffices (both indifferent : Bool) := !both || indifferent

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 32).take 3 = ["(ישעיהו", "מה,", "יח)"]) else
  if p = «house-of-hillel» then decide ((words.drop 58).take 2 = ["בית", "הילל"]) else
  if p = «house-of-shammai» then decide ((words.drop 61).take 2 = ["כבית", "שמאי:"]) else
  if p = «rabban-gamliel» then decide ((context88bp10.drop 3).take 1 = ["ר\"ג"]) else
  false

theorem noOption (f s : Bool) :
    (inPassage «isaiah» = true ∧
     (context88ap18.drop 15).take 9 = ["עובד", "את", "רבו", "יום", "אחד", "ואת", "עצמו", "יום", "אחד"] ∧
     (words.drop 7).take 4 = ["לישא", "שפחה", "אינו", "יכול"] ∧
     (words.drop 15).take 5 = ["לישא", "בת", "חורין", "אינו", "יכול"] ∧
     (words.drop 39).take 2 = ["לשבת", "יצרה"]) ∧
    (available f s = (false,false) ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem revisedRemedy (half debt : Nat) :
    (inPassage «house-of-hillel» = true ∧
     inPassage «house-of-shammai» = true ∧
     (words.drop 57).take 6 = ["וחזרו", "בית", "הילל", "להורות", "כבית", "שמאי:"]) ∧
    ((debt + half = 2*half) ↔ debt = half) := by
  refine ⟨by decide, ?_⟩
  omega

theorem habit (c : Bool) :
    ((context88bp3.drop 8).take 6 = ["שחט", "גדי", "יאכל", "שחט", "טלה", "יאכל"] ∧
     (words.drop 65).take 6 = ["שחט", "גדי", "יאכל", "אע\"ג", "דרגיל", "בטלה"] ∧
     (words.drop 71).take 8 = ["שחט", "טלה", "יאכל", "אף", "על", "גב", "דרגיל", "בגדי"]) ∧
    (acceptable false c ≠ acceptable true c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem royalPair (b i : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (context88bp10.drop 6).take 8 = ["מלכה", "ומלך", "דדעתן", "קלה", "עליהן", "יאכלו", "מן", "הראשון"] ∧
     (words.drop 87).take 6 = ["אין", "נמנין", "על", "שני", "פסחים", "כאחד"] ∧
     (words.drop 93).take 3 = ["מתניתין", "במלך", "ומלכה"]) ∧
    (firstSuffices b i ≠ firstSuffices b false ↔ b = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases i <;> decide

end Talmud.DividedStatusAndTheRoyalChoice
