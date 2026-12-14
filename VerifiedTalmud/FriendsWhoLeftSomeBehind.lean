import VerifiedTalmud.Catalog
/-! 102a:2–5. The first flag selects Rabbi Yehuda’s view, the second says they left some friends behind. Only if they left no one must they bless on leaving and returning. On the Rabbis’ view, which he follows, no new blessing is needed whatever was eaten; the baraita mentions uprooting to show the strength of Rabbi Yehuda’s view. -/
namespace Talmud.FriendsWhoLeftSomeBehind
open Catalog

def paragraph2 : List String := ["רבי", "יהודה", "דתניא", "חברים", "שהיו", "מסובין", "ועקרו", "רגליהם", "לילך", "לבית", "הכנסת", "או", "לבית", "המדרש", "כשהן", "יוצאין", "אין", "טעונין", "ברכה", "למפרע", "וכשהן", "חוזרין", "אין", "טעונין", "ברכה", "לכתחלה", "אמר", "רבי", "יהודה", "במה", "דברים", "אמורים", "בזמן", "שהניחו.", "שם", "מקצת", "חברים", "אבל", "לא", "הניחו", "שם", "מקצת", "חברים", "כשהן", "יוצאין", "טעונין", "ברכה", "למפרע", "וכשהן", "חוזרין", "טעונין", "ברכה", "לכתחלה"]
def paragraph3 : List String := ["אלא", "טעמא", "דבדברים", "הטעונין", "ברכה", "לאחריהן", "במקומן", "דכשהן", "יוצאין", "אין", "טעונין", "ברכה", "למפרע", "וכשהן", "חוזרין", "אין", "טעונין", "ברכה", "לכתחלה", "אבל", "דברים", "שאין", "טעונין", "ברכה", "לאחריהן", "במקומן", "אפילו", "לרבנן", "כשהן", "יוצאין", "טעונין", "ברכה", "למפרע", "וכשהן", "חוזרין", "טעונין", "ברכה", "לכתחילה"]
def paragraph4 : List String := ["לימא", "תיהוי", "תיובתא", "דר'", "יוחנן", "ולאו", "מי", "אותביניה", "חדא", "זימנא", "נימא", "מהא", "נמי", "תיהוי", "תיובתא"]
def paragraph5 : List String := ["אמר", "לך", "ר'", "יוחנן", "הוא", "הדין", "דאפילו", "דברים", "שאין", "טעונין", "ברכה", "לאחריהם", "במקומן", "נמי", "אין", "צריכין", "לברך", "והא", "דקתני", "עקרו", "רגליהן", "להודיעך", "כחו", "דר'", "יהודה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev blessingNeeded (yehudaView leftSome : Bool) := yehudaView && !leftSome

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 4 = ["אמר", "רבי", "יהודה", "במה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 106).take 4 = ["אמר", "לך", "ר'", "יוחנן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 37).take 6 = ["אבל", "לא", "הניחו", "שם", "מקצת", "חברים"]) ∧
    (blessingNeeded true l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 110).take 6 = ["הוא", "הדין", "דאפילו", "דברים", "שאין", "טעונין"]) ∧
    (blessingNeeded false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FriendsWhoLeftSomeBehind
