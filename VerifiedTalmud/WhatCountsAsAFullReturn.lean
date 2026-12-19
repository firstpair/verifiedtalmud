import VerifiedTalmud.Catalog
/-! 25b:3–8. For gaming, interest and racing, interpret the first flag as destroying the relevant equipment or papers. The second covers full cessation even in the named marginal cases, free play, lending to a gentile or racing in the wilderness. For the Sabbatical produce merchant require the next relevant year and abstention. In the example model surrender of all two hundred zuz as a gift to the poor, allowing additional gifts and testing exactly when the monetary element is missing. -/
namespace Talmud.WhatCountsAsAFullReturn
open Catalog

def paragraph3 : List String := ["מיתיבי", "המשחק", "בקוביא", "אלו", "הן", "המשחקים", "בפיספסים", "ולא", "בפיספסים", "בלבד", "אמרו", "אלא", "אפילו", "קליפי", "אגוזים", "וקליפי", "רימונים"]
def paragraph4 : List String := ["ואימתי", "חזרתן", "משישברו", "את", "פיספסיהן", "ויחזרו", "בהן", "חזרה", "גמורה", "דאפילו", "בחנם", "לא", "עבדי"]
def paragraph5 : List String := ["מלוה", "בריבית", "אחד", "המלוה", "ואחד", "הלוה", "ואימתי", "חזרתן", "משיקרעו", "את", "שטריהן", "ויחזרו", "בהן", "חזרה", "גמורה", "אפילו", "לנכרי", "לא", "מוזפי"]
def paragraph6 : List String := ["ומפריחי", "יונים", "אלו", "שממרין", "את", "היונים", "ולא", "יונים", "בלבד", "אמרו", "אלא", "אפילו", "בהמה", "חיה", "ועוף", "ואימתי", "חזרתן", "משישברו", "את", "פגמיהן", "ויחזרו", "בהן", "חזרה", "גמורה", "דאפי'", "במדבר", "נמי", "לא", "עבדי"]
def paragraph7 : List String := ["סוחרי", "שביעית", "אלו", "שנושאין", "ונותנין", "בפירות", "שביעית", "ואימתי", "חזרתן", "משתגיע", "שביעית", "אחרת", "ויבדלו"]
def paragraph8 : List String := ["וא\"ר", "נחמיה", "לא", "חזרת", "דברים", "בלבד", "אמרו", "אלא", "חזרת", "ממון", "כיצד", "אומר", "אני", "פלוני", "בר", "פלוני", "כינסתי", "מאתים", "זוז", "בפירות", "שביעית", "והרי", "הן", "נתונין", "במתנה", "לעניים"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
def context25bp8 : List String := ["וא\"ר", "נחמיה", "לא", "חזרת", "דברים", "בלבד", "אמרו", "אלא", "חזרת", "ממון", "כיצד", "אומר", "אני", "פלוני", "בר", "פלוני", "כינסתי", "מאתים", "זוז", "בפירות", "שביעית", "והרי", "הן", "נתונין", "במתנה", "לעניים"]
inductive Trade where
  | dice | interest | racing | produce
  deriving DecidableEq
def completed (trade : Trade) (breakOrTear abstain nextCycle : Bool) :=
  abstain && (if trade == .produce then nextCycle else breakOrTear)
def enoughGift (earnings gift : Nat) := earnings ≤ gift
def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((context25bp8.drop 0).take 2 = ["וא\"ר", "נחמיה"]) else
  false

theorem textualCase (t : Trade) (d a n : Bool) :
    ((words.drop 1).take 2 = ["המשחק", "בקוביא"] ∧
     (words.drop 12).take 5 = ["אפילו", "קליפי", "אגוזים", "וקליפי", "רימונים"] ∧
     (words.drop 19).take 3 = ["משישברו", "את", "פיספסיהן"] ∧
     (words.drop 26).take 4 = ["דאפילו", "בחנם", "לא", "עבדי"] ∧
     (words.drop 32).take 4 = ["אחד", "המלוה", "ואחד", "הלוה"] ∧
     (words.drop 38).take 3 = ["משיקרעו", "את", "שטריהן"] ∧
     (words.drop 45).take 4 = ["אפילו", "לנכרי", "לא", "מוזפי"] ∧
     (words.drop 60).take 4 = ["אפילו", "בהמה", "חיה", "ועוף"] ∧
     (words.drop 66).take 3 = ["משישברו", "את", "פגמיהן"] ∧
     (words.drop 74).take 4 = ["במדבר", "נמי", "לא", "עבדי"]) ∧
    (t ≠ .produce → (completed t d a n = true ↔ d = true ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> cases a <;> cases n <;> decide

theorem consequence (d a n : Bool) (gift : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 78).take 2 = ["סוחרי", "שביעית"] ∧
     (words.drop 87).take 4 = ["משתגיע", "שביעית", "אחרת", "ויבדלו"] ∧
     (words.drop 93).take 8 = ["לא", "חזרת", "דברים", "בלבד", "אמרו", "אלא", "חזרת", "ממון"] ∧
     (words.drop 107).take 3 = ["כינסתי", "מאתים", "זוז"] ∧
     (words.drop 114).take 3 = ["נתונין", "במתנה", "לעניים"]) ∧
    ((completed .produce d a n = true ∧ ¬ enoughGift 200 gift) ↔ a = true ∧ n = true ∧ gift < 200) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases n <;> simp [completed, enoughGift]

end Talmud.WhatCountsAsAFullReturn
