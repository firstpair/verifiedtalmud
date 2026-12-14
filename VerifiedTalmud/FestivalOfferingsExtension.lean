import VerifiedTalmud.Catalog
/-! 72b:8–10. Represent the successive textual grounds as membership flags, allowing overlap between the classes. The final festival list supplies a basis even without an earlier classification. This models the offerings, leaving the harvest question open. -/
namespace Talmud.FestivalOfferingsExtension
open Catalog

def paragraph8 : List String := ["אבל", "לקצירה", "לא", "והתניא", "רבי", "אומר", "(ויקרא", "כג,", "מד)", "וידבר", "משה", "את", "מועדי", "ה'", "מה", "תלמוד", "לומר", "לפי", "שלא", "למדנו", "אלא", "לתמיד", "ופסח", "שנאמר", "בהן", "(במדבר", "ט,", "ב)", "במועדו", "(במדבר", "כח,", "ב)", "במועדו", "ואפילו", "בשבת", "במועדו", "ואפילו", "בטומאה"]
def paragraph9 : List String := ["שאר", "קרבנות", "הצבור", "מנין", "תלמוד", "לומר", "(במדבר", "כט,", "לט)", "אלה", "תעשו", "לה'", "במועדיכם"]
def paragraph10 : List String := ["מנין", "לרבות", "עומר", "והקרב", "עמו", "שתי", "הלחם", "והקרב", "עמהן", "תלמוד", "לאמר", "וידבר", "משה", "את", "מועדי", "ה'", "הכתוב", "קבע", "מועד", "לכולן"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev scheduled (daily paschal communal festival : Bool) := daily || paschal || communal || festival

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 1 = ["רבי"]) else
  if p = «moses» then decide ((words.drop 10).take 1 = ["משה"]) else
  false

theorem textualCase (d p c f : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «moses» = true ∧
     (words.drop 4).take 2 = ["רבי", "אומר"] ∧
     (words.drop 17).take 6 = ["לפי", "שלא", "למדנו", "אלא", "לתמיד", "ופסח"] ∧
     (words.drop 38).take 4 = ["שאר", "קרבנות", "הצבור", "מנין"]) ∧
    (scheduled d p c f ≠ (d || p) ↔ d = false ∧ p = false ∧ (c = true ∨ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> cases c <;> cases f <;> decide

theorem consequence (d p c : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «moses» = true ∧
     (words.drop 53).take 7 = ["עומר", "והקרב", "עמו", "שתי", "הלחם", "והקרב", "עמהן"] ∧
     (words.drop 9).take 4 = ["וידבר", "משה", "את", "מועדי"] ∧
     (words.drop 67).take 4 = ["הכתוב", "קבע", "מועד", "לכולן"]) ∧
    (scheduled d p c true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> cases c <;> decide

end Talmud.FestivalOfferingsExtension
