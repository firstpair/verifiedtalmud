import VerifiedTalmud.Catalog
/-! 130a:4–5, 130a:6–7, 130a:8–9, 130a:10–12, 130a:13–14, 130a:15–16, 130a:17. For the first group record the common firstborn and gifts rule, work and shearing, milk and offspring, liability outside, and substitution in order. Track firstborn and tithed animals as exceptions to the stated dead animal redemption. Use the stated cases after redemption, taking the offspring as conceived beforehand. An earlier temporary blemish leaves the same five outcomes as initial soundness. Death in this group leads to burial. Compare the proposed extension of ordinary gifts to sacrifices with the restricted reading. The firstborn objection begins a separate attempt to block that extension without the limiting word. Index the successive objections from firstborn, shearing, present tithing and past tithing by zero through three. Represent a proposed example by the first objection still applicable. Advancing it one place removes exactly that objection. Once the individual test is replaced with eligibility for others of the same kind, apply the same kind criterion to source and target. Even a positive answer supplies no asymmetry. Reverse the classes in the earlier extension test. Here it is the ordinary animal that would acquire the extra portions in the absence of a limit. This is the proposal before the waving difficulty. Require the inner location to stand before God and exclude ordinary meat from entry into the courtyard. The location test has a solution for sacred meat alone. -/
namespace Talmud.BlemishOrderAndPriestlyPortions
open Catalog

def paragraph4 : List String := ["כל", "הקדשים", "שקדם", "מום", "קבוע", "להקדשן", "ונפדו", "חייבין", "בבכורה", "ובמתנות", "ויוצאין", "לחולין", "להגזז", "ולהעבד", "וולדן", "וחלבן", "מותר", "לאחר", "פדיונן"]
def paragraph5 : List String := ["והשוחטן", "בחוץ", "פטור", "ואין", "עושין", "תמורה", "ואם", "מתו", "יפדו", "חוץ", "מן", "הבכור", "ומן", "המעשר"]
def paragraph6 : List String := ["כל", "שקדם", "הקדשן", "את", "מומן", "או", "מום", "עובר", "קודם", "להקדשן", "ולאחר", "מכאן", "נולד", "להם", "מום", "קבוע", "ונפדו", "פטורין", "מן", "הבכורה", "ומן", "המתנות", "ואינן", "יוצאין", "לחולין", "להגזז", "ולהעבד"]
def paragraph7 : List String := ["וולדן", "וחלבן", "אסור", "לאחר", "פדיונן", "והשוחטן", "בחוץ", "חייב", "ועושין", "תמורה", "ואם", "מתו", "יקברו:"]
def paragraph8 : List String := ["גמ׳", "טעמא", "דכתב", "רחמנא", "אותם", "הא", "לאו", "הכי", "הוה", "אמינא", "קדשים", "חייבין", "במתנות"]
def paragraph9 : List String := ["איכא", "למיפרך", "מה", "לחולין", "שכן", "חייבין", "בבכורה"]
def paragraph10 : List String := ["תיתי", "מזכרים", "מה", "לזכרים", "שכן", "חייבין", "בראשית", "הגז"]
def paragraph11 : List String := ["מתיישים", "מה", "לתיישים", "שכן", "נכנסין", "לדיר", "להתעשר"]
def paragraph12 : List String := ["מזקנים", "מה", "לזקנים", "שכן", "נכנסו", "לדיר", "להתעשר"]
def paragraph13 : List String := ["מלקוח", "ויתום", "מה", "ללקוח", "ויתום", "שכן", "נכנסין", "במינן", "לדיר", "להתעשר"]
def paragraph14 : List String := ["במינן", "קאמרת", "קדשים", "נמי", "במינן", "נכנסין", "לדיר", "להתעשר"]
def paragraph15 : List String := ["ויהיו", "חולין", "חייבין", "בחזה", "ושוק", "מקל", "וחומר", "ומה", "קדשים", "שאין", "חייבים", "במתנות", "חייבין", "בחזה", "ושוק", "חולין", "שחייבין", "במתנות", "אינו", "דין", "שחייבין", "בחזה", "ושוק"]
def paragraph16 : List String := ["אמר", "קרא", "(דברים", "יח,", "ג)", "וזה", "יהיה", "משפט", "הכהנים", "זה", "אין", "מידי", "אחרינא", "לא"]
def paragraph17 : List String := ["אלא", "טעמא", "דכתב", "רחמנא", "זה", "הא", "לאו", "הכי", "הוה", "אמינא", "חולין", "חייבין", "בחזה", "ושוק", "והא", "בעי", "תנופה", "היכא", "לינופינהו", "אי", "אבראי", "(ויקרא", "ז,", "ל)", "לפני", "ה'", "כתיב"]
def context130ap3 : List String := ["ת\"ל", "(ויקרא", "ז,", "לד)", "ואתן", "אותם", "לאהרן", "הכהן", "ולבניו", "לחק", "עולם", "אין", "לו", "אלא", "מה", "שאמור", "בענין"]
def context130ap2 : List String := ["שהיה", "בדין", "ומה", "אם", "החולין", "שאינן", "חייבים", "בחזה", "ושוק", "חייבים", "במתנות", "קדשים", "שחייבים", "בחזה", "ושוק", "אינו", "דין", "שחייבים", "במתנות"]
def context130bp1 : List String := ["אי", "אגואי", "קא", "מעייל", "חולין", "לעזרה", "הלכך", "לא", "אפשר"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17

inductive History where
  | permanentFirst | soundFirst | transientFirst
  deriving DecidableEq
open History
def fullRelease (h : History) := h == permanentFirst
def after (h : History) :=
  let ordinary := fullRelease h
  (ordinary, ordinary, ordinary, !ordinary, !ordinary)
def redeemDead (h : History) (special : Bool) := fullRelease h && !special
def portion (sacred restrictive : Bool) := !sacred || !restrictive
def objection (round : Nat) (feature : Nat) := round ≤ feature
def mayWave (inside sacred : Bool) := inside && (sacred || !inside)

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((context130ap3.drop 6).take 2 = ["לאהרן", "הכהן"]) else
  false

theorem exceptionClause (x : Bool) :
    ((words.drop 2).take 8 = ["שקדם", "מום", "קבוע", "להקדשן", "ונפדו", "חייבין", "בבכורה", "ובמתנות"] ∧
     (words.drop 25).take 8 = ["ואם", "מתו", "יפדו", "חוץ", "מן", "הבכור", "ומן", "המעשר"]) ∧
    (after permanentFirst = (true,true,true,false,false) ∧ (redeemDead permanentFirst x = true ↔ x = false)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem residue (h : History) :
    ((words.drop 38).take 11 = ["או", "מום", "עובר", "קודם", "להקדשן", "ולאחר", "מכאן", "נולד", "להם", "מום", "קבוע"] ∧
     (words.drop 65).take 8 = ["והשוחטן", "בחוץ", "חייב", "ועושין", "תמורה", "ואם", "מתו", "יקברו:"]) ∧
    ((after h = (false,false,false,true,true) ↔ h ≠ permanentFirst) ∧ redeemDead transientFirst false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem restriction (s : Bool) :
    (inPassage «aaron» = true ∧
     (context130ap2.drop 9).take 3 = ["חייבים", "במתנות", "קדשים"] ∧
     (words.drop 74).take 4 = ["טעמא", "דכתב", "רחמנא", "אותם"] ∧
     (words.drop 90).take 3 = ["שכן", "חייבין", "בבכורה"]) ∧
    (portion s false ≠ portion s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem sequence (r f : Nat) :
    ((words.drop 95).take 6 = ["מה", "לזכרים", "שכן", "חייבין", "בראשית", "הגז"] ∧
     (words.drop 101).take 7 = ["מתיישים", "מה", "לתיישים", "שכן", "נכנסין", "לדיר", "להתעשר"] ∧
     (words.drop 108).take 7 = ["מזקנים", "מה", "לזקנים", "שכן", "נכנסו", "לדיר", "להתעשר"]) ∧
    ((objection r f ∧ ¬objection (r+1) f) ↔ r = f) := by
  refine ⟨by decide, ?_⟩
  unfold objection
  omega

theorem kind (k : Bool) :
    ((words.drop 115).take 2 = ["מלקוח", "ויתום"] ∧
     (words.drop 127).take 6 = ["קדשים", "נמי", "במינן", "נכנסין", "לדיר", "להתעשר"]) ∧
    ((true && !k) = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem reverseDirection (s : Bool) :
    ((words.drop 133).take 7 = ["ויהיו", "חולין", "חייבין", "בחזה", "ושוק", "מקל", "וחומר"] ∧
     (words.drop 165).take 5 = ["זה", "אין", "מידי", "אחרינא", "לא"]) ∧
    (portion (!s) false ≠ portion (!s) true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem noLocation (place : Bool) :
    ((context130bp1.drop 2).take 4 = ["קא", "מעייל", "חולין", "לעזרה"] ∧
     (words.drop 184).take 7 = ["והא", "בעי", "תנופה", "היכא", "לינופינהו", "אי", "אבראי"] ∧
     (words.drop 196).take 1 = ["כתיב"]) ∧
    (mayWave place false = false ∧ mayWave place true = place) := by
  refine ⟨by decide, ?_⟩
  cases place <;> decide

end Talmud.BlemishOrderAndPriestlyPortions
