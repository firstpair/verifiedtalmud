import VerifiedTalmud.Catalog
import VerifiedTalmud.SaleBeforeTheOxVerdict
/-! 45a:1. Use the preceding sale cutoff for the four acts listed before verdict. Even a custodian held to the stricter return rule meets it throughout this interval. Following Rabba, the owner’s lost opportunity to prevent a verdict in the animal’s absence matters to the Rabbis. Rabbi Ya’akov recognizes even a late return. Compare discharge alone. -/
namespace Talmud.TheOxReturnedAfterJudgment
open Catalog

def words : List String := ["מכור", "הקדישו", "מוקדש", "שחטו", "בשרו", "מותר", "החזירו", "שומר", "לבית", "בעליו", "מוחזר"]
def context44bp23 : List String := ["גמ׳", "תנו", "רבנן", "שור", "שהמית", "עד", "שלא", "נגמר", "דינו", "מכרו"]
def context45ap2 : List String := ["משנגמר", "דינו", "מכרו", "אינו", "מכור", "הקדישו", "אינו", "מוקדש", "שחטו", "בשרו", "אסור", "החזירו", "שומר", "לבית", "בעליו", "אינו", "מוחזר", "ר'", "יעקב", "אומר", "אף", "משנגמר", "דינו", "החזירו", "שומר", "לבעליו", "מוחזר"]
def context45ap4 : List String := ["אמר", "רבה", "דכולי", "עלמא", "אומרין", "באיסורי", "הנאה", "הרי", "שלך", "לפניך", "דא\"כ", "נפלוג", "לענין", "חמץ", "בפסח"]
def context45ap5 : List String := ["אלא", "הכא", "בגומרין", "דינו", "של", "שור", "שלא", "בפניו", "קמיפלגי", "דרבנן", "סברי", "אין", "גומרין", "דינו", "של", "שור", "אלא", "בפניו", "דאמר", "ליה", "אי", "אהדרתיה", "ניהלי", "הוה", "מערקנא", "ליה", "לאגמא", "השתא", "אתפשתיה", "לתוראי", "בידא", "דלא", "יכילנא", "לאשתעויי", "דינא", "בהדיה"]


def discharge (acceptsLate : Bool) (t v : Nat) :=
  SaleBeforeTheOxVerdict.transferable t v ∨ acceptsLate = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-qorshai» then decide ((context45ap2.drop 17).take 3 = ["ר'", "יעקב", "אומר"]) else
  if p = «rabbah-b-nachmani» then decide ((context45ap4.drop 0).take 2 = ["אמר", "רבה"]) else
  false

theorem early (t v : Nat) (view : Bool) :
    ((context44bp23.drop 3).take 7 = ["שור", "שהמית", "עד", "שלא", "נגמר", "דינו", "מכרו"] ∧
     (context45ap2.drop 0).take 5 = ["משנגמר", "דינו", "מכרו", "אינו", "מכור"] ∧
     (words.drop 0).take 11 = ["מכור", "הקדישו", "מוקדש", "שחטו", "בשרו", "מותר", "החזירו", "שומר", "לבית", "בעליו", "מוחזר"]) ∧
    (SaleBeforeTheOxVerdict.transferable t v → discharge view t v ∧ discharge false t v) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact ⟨Or.inl h, Or.inl h⟩

theorem late (t v : Nat) :
    (inPassage «rabbi-yaakov-b-qorshai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (context45ap5.drop 11).take 7 = ["אין", "גומרין", "דינו", "של", "שור", "אלא", "בפניו"] ∧
     (words.drop 6).take 5 = ["החזירו", "שומר", "לבית", "בעליו", "מוחזר"]) ∧
    ((discharge true t v ∧ ¬ discharge false t v) ↔ v ≤ t) := by
  refine ⟨by decide, ?_⟩
  simp [discharge, SaleBeforeTheOxVerdict.transferable]

end Talmud.TheOxReturnedAfterJudgment
