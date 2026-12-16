import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3b:5–6. The war of Gog and Magog precedes the departure of the opportunistic converts and the ensuing derision. The positions order events within the narrative. For the derision described here, any two days satisfying the restriction must be the same day. -/
namespace Talmud.TheDayOfDerision
open Catalog

def paragraph5 : List String := ["כיון", "שרואין", "מלחמת", "גוג", "ומגוג", "אומר", "להן", "על", "מה", "באתם", "אומרים", "לו", "על", "ה'", "ועל", "משיחו", "שנאמר", "(תהלים", "ב,", "א)", "למה", "רגשו", "גוים", "ולאומים", "יהגו", "ריק", "[וגו']"]
def paragraph6 : List String := ["וכל", "אחד", "מנתק", "מצותו", "והולך", "שנאמר", "(תהלים", "ב,", "ג)", "ננתקה", "את", "מוסרותימו", "[וגו]", "והקב\"ה", "יושב", "ומשחק", "שנאמר", "יושב", "בשמים", "ישחק", "וגו'", "א\"ר", "יצחק", "אין", "לו", "להקב\"ה", "שחוק", "אלא", "אותו", "היום", "בלבד"]

def words : List String := paragraph5 ++ paragraph6
abbrev account331 (war departure response : Nat) := war < departure ∧ departure < response
abbrev confined331 (day event : Nat) := day = event

def inPassage (p : Person) : Bool :=
  if p = «gog-of-magog» then decide ((words.drop 3).take 1 = ["גוג"]) else
  if p = «magog» then decide ((words.drop 4).take 1 = ["ומגוג"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 49).take 1 = ["יצחק"]) else
  false

theorem textualCase (w d r : Nat) :
    (inPassage «gog-of-magog» = true ∧
     inPassage «magog» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 5 = ["כיון", "שרואין", "מלחמת", "גוג", "ומגוג"] ∧
     (words.drop 27).take 5 = ["וכל", "אחד", "מנתק", "מצותו", "והולך"] ∧
     (words.drop 40).take 3 = ["והקב\"ה", "יושב", "ומשחק"]) ∧
    (account331 w d r → w < r) := by
  refine ⟨by decide, ?_⟩
  unfold account331
  omega

theorem consequence (a b e : Nat) :
    (inPassage «gog-of-magog» = true ∧
     inPassage «magog» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 48).take 10 = ["א\"ר", "יצחק", "אין", "לו", "להקב\"ה", "שחוק", "אלא", "אותו", "היום", "בלבד"]) ∧
    (confined331 a e → confined331 b e → a = b) := by
  refine ⟨by decide, ?_⟩
  unfold confined331
  omega

end Talmud.TheDayOfDerision
