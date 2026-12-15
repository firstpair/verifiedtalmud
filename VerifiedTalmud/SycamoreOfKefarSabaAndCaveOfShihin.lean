import VerifiedTalmud.Catalog
/-! 61a:11–12. The flags mark that the tree was presumed impure and that a skull was later found in its roots. With both, the old presumption proved right although the search had found nothing. The flags mark that the searchers reached ground smooth as a fingernail and that impurity was found there later. Both together show the search missed it. Rabbi Yosei is the Tanna Rabbi Yose ben Ḥalafta. -/
namespace Talmud.SycamoreOfKefarSabaAndCaveOfShihin
open Catalog

def paragraph11 : List String := ["תניא", "אמר", "ר\"מ", "מעשה", "בשקמה", "של", "כפר", "סבא", "שהיו", "מחזיקין", "בה", "טומאה", "ובדקו", "ולא", "מצאו", "לימים", "נשבה", "בו", "הרוח", "ועקרתו", "ונמצא", "גולגולת", "של", "מת", "תחובה", "לו", "בעיקרו", "אמרו", "לו", "משם", "ראיה", "אימר", "לא", "בדקו", "כל", "צרכו"]
def paragraph12 : List String := ["תניא", "א\"ר", "יוסי", "מעשה", "במערה", "של", "שיחין", "שהיו", "מחזיקין", "בה", "טומאה", "ובדקו", "עד", "שהגיעו", "לקרקע", "שהיתה", "חלקה", "כצפורן", "ולא", "מצאו", "לימים", "נכנסו", "בה", "פועלים", "מפני", "הגשמים", "ונתזו", "בקרדומותיהן", "ומצאו", "מכתשת", "מלאה", "עצמות", "אמרו", "לו", "משם", "ראיה", "אימר", "לא", "בדקו", "כל", "צרכו"]

def words : List String := paragraph11 ++ paragraph12
abbrev traditionVindicated (presumedImpure skullFound : Bool) : Bool := presumedImpure && skullFound
abbrev searchMissed (reachedSmoothGround foundLater : Bool) : Bool := reachedSmoothGround && foundLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 38).take 1 = ["יוסי"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 20).take 7 = ["ונמצא", "גולגולת", "של", "מת", "תחובה", "לו", "בעיקרו"]) ∧
    (traditionVindicated p s = true ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (r f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 49).take 5 = ["שהגיעו", "לקרקע", "שהיתה", "חלקה", "כצפורן"]) ∧
    (searchMissed r f = true ↔ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> decide

end Talmud.SycamoreOfKefarSabaAndCaveOfShihin
