import VerifiedTalmud.Catalog
/-! 59b:1. The pledge leaves the underlying title with the owner. At redemption this title permits the prospective consecration in the example, whereas the sold-field comparison lacks that premise. Rav Sheisha’s variation delays unilateral redemption. Rav Ashi objects that the owner still controls the later step. A guaranteed date cannot represent the absence of any unilateral power to divorce. -/
namespace Talmud.RedeemingThePledgedField
open Catalog

def words : List String := ["שדה", "זו", "שמשכנתי", "לך", "לכשאפדנה", "ממך", "תיקדש", "דקדשה"]
def context59ap16 : List String := ["מתקיף", "לה", "רב", "פפא", "מי", "דמי", "התם", "גופא", "ופירות", "בידא", "דלוקח", "הכא", "גופה", "בידה", "הוא", "הא", "לא", "דמיא", "אלא", "לאומר", "לחבירו"]
def context59bp2 : List String := ["מתקיף", "לה", "רב", "שישא", "בריה", "דרב", "אידי", "מי", "דמי", "התם", "בידו", "לפדותה", "הכא", "אין", "בידה", "לגרש", "עצמה", "הא", "לא", "דמיא", "אלא", "לאומר", "לחבירו", "שדה", "זו", "שמשכנתי", "לך", "לעשר", "שנים", "לכשאפדנה", "ממך", "תיקדש", "דקדשה"]
def context59bp3 : List String := ["מתקיף", "לה", "רב", "אשי", "מי", "דמי", "התם", "לעשר", "שנים", "מיהא", "בידו", "לפדותה", "הכא", "אין", "בידה", "לגרש", "עצמה", "לעולם"]


def trigger (title : Bool) (redeem year : Nat) := title = true ∧ redeem ≤ year

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context59ap16.drop 0).take 4 = ["מתקיף", "לה", "רב", "פפא"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((context59bp2.drop 2).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  if p = «rav-ashi» then decide ((context59bp3.drop 2).take 2 = ["רב", "אשי"]) else
  false

theorem title (y : Nat) :
    (inPassage «rav-pappa» = true ∧
     (context59ap16.drop 6).take 5 = ["התם", "גופא", "ופירות", "בידא", "דלוקח"] ∧
     (words.drop 0).take 8 = ["שדה", "זו", "שמשכנתי", "לך", "לכשאפדנה", "ממך", "תיקדש", "דקדשה"]) ∧
    (trigger true y y ∧ ¬ trigger false y y) := by
  refine ⟨by decide, ?_⟩
  simp [trigger]

theorem delayed (y : Nat) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rav-ashi» = true ∧
     (context59bp2.drop 27).take 5 = ["לעשר", "שנים", "לכשאפדנה", "ממך", "תיקדש"] ∧
     (context59bp3.drop 13).take 5 = ["אין", "בידה", "לגרש", "עצמה", "לעולם"] ∧
     (words.drop 4).take 3 = ["לכשאפדנה", "ממך", "תיקדש"]) ∧
    ((trigger true 10 y ↔ 10 ≤ y) ∧ (∃ n, trigger true 10 n) ∧ ¬ (∀ n, trigger true 10 n)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · simp [trigger]
  · exact ⟨⟨10, by simp [trigger]⟩, fun h => (by have h0 := h 0; simp [trigger] at h0)⟩

end Talmud.RedeemingThePledgedField
