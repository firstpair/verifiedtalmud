import VerifiedTalmud.Catalog
/-! 113a:5–6. Test the creditor’s described two-item case. Court procedure alone does not authorize personal entry or taking both items. The flag for outside applies to the creditor. Use elapsed full days for Rabban Shimon ben Gamliel’s time limit. The pillow is returned at night and the plow by day while the debtor lives. After the limit his view permits sale through court. -/
namespace Talmud.EntryAndUseOfPledgedTools
open Catalog

def paragraph5 : List String := ["מתני׳", "המלוה", "את", "חבירו", "לא", "ימשכננו", "אלא", "בב\"ד", "ולא", "יכנס", "לביתו", "ליטול", "משכונו", "שנאמר", "(דברים", "כד,", "יא)", "בחוץ", "תעמוד", "היו", "לו", "שני", "כלים", "נוטל", "אחד", "ומניח", "אחד"]
def paragraph6 : List String := ["ומחזיר", "את", "הכר", "בלילה", "ואת", "המחרישה", "ביום", "ואם", "מת", "אינו", "מחזיר", "ליורשיו", "רשב\"ג", "אומר", "אף", "לעצמו", "אינו", "מחזיר", "אלא", "עד", "שלשים", "יום", "ומשלשים", "יום", "ולהלן", "מוכרן", "בב\"ד:"]

def words : List String := paragraph5 ++ paragraph6
def context113ap6 : List String := ["ומחזיר", "את", "הכר", "בלילה", "ואת", "המחרישה", "ביום", "ואם", "מת", "אינו", "מחזיר", "ליורשיו", "רשב\"ג", "אומר", "אף", "לעצמו", "אינו", "מחזיר", "אלא", "עד", "שלשים", "יום", "ומשלשים", "יום", "ולהלן", "מוכרן", "בב\"ד:"]
def allowed (court outside oneLeft : Bool) := court && outside && oneLeft
def returned (pillow daylight ownerAlive : Bool) (elapsed : Nat) :=
  ownerAlive && (pillow != daylight) && decide (elapsed < 30)
def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context113ap6.drop 12).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (o l : Bool) :
    ((words.drop 4).take 4 = ["לא", "ימשכננו", "אלא", "בב\"ד"] ∧
     (words.drop 17).take 2 = ["בחוץ", "תעמוד"] ∧
     (words.drop 23).take 4 = ["נוטל", "אחד", "ומניח", "אחד"]) ∧
    (allowed true o l = true ↔ o = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases l <;> decide

theorem consequence (d : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 27).take 7 = ["ומחזיר", "את", "הכר", "בלילה", "ואת", "המחרישה", "ביום"] ∧
     (words.drop 34).take 5 = ["ואם", "מת", "אינו", "מחזיר", "ליורשיו"] ∧
     (words.drop 49).take 5 = ["ומשלשים", "יום", "ולהלן", "מוכרן", "בב\"ד:"]) ∧
    ((returned true false true d = true ↔ d < 30) ∧ returned false true true d = returned true false true d ∧ returned true false false d = false) := by
  refine ⟨by decide, ?_⟩
  simp [returned]

end Talmud.EntryAndUseOfPledgedTools
