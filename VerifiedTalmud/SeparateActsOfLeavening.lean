import VerifiedTalmud.Catalog
/-! 55a:10, 55a:11, 55a:12. Count each named prohibited act once when present and independently qualifying. Moving from no baking to baking adds one for any pattern of kneading and shaping. Compare a rule restricted to the primary part with one that also protects the priests’ portion. The later reply locates this second inclusion in the word for their portion. It needs baking as a model of an independent act, extending even to smoothing. Contrast counting the separate acts with a single charge for any positive number. -/
namespace Talmud.SeparateActsOfLeavening
open Catalog

def paragraph10 : List String := ["מתני׳", "כל", "המנחות", "נילושות", "בפושרין", "ומשמרן", "שלא", "יחמיצו", "ואם", "החמיצו", "שיריה", "עובר", "בלא", "תעשה", "שנאמר", "(ויקרא", "ב,", "יא)", "כל", "המנחה", "אשר", "תקריבו", "לה'", "לא", "תעשה", "חמץ", "וחייב", "על", "לישתה", "ועל", "עריכתה", "ועל", "אפייתה"]
def paragraph11 : List String := ["גמ׳", "מנא", "הני", "מילי", "אמר", "ריש", "לקיש", "דאמר", "קרא", "(ויקרא", "ו,", "י)", "לא", "תאפה", "חמץ", "חלקם", "אפילו", "חלקם", "לא", "תאפה", "חמץ"]
def paragraph12 : List String := ["והאי", "להכי", "הוא", "דאתא", "האי", "מיבעי", "ליה", "לכדתניא", "לא"]
def context55bp1 : List String := ["תאפה", "חמץ", "מה", "ת\"ל", "והלא", "כבר", "נאמר", "(ויקרא", "ב,", "יא)", "לא", "תעשה", "חמץ", "לפי", "שנאמר", "לא", "תעשה", "חמץ", "יכול", "לא", "יהא", "חייב", "אלא", "אחת", "על", "כולם", "ת\"ל", "(ויקרא", "ו,", "י)", "לא", "תאפה"]
def context55bp2 : List String := ["אפייה", "בכלל", "היתה", "למה", "יצאת", "להקיש", "אליה", "מה", "אפייה", "מיוחדת", "שהיא", "מעשה", "יחידי", "וחייבין", "עליה", "בפני", "עצמה", "אף", "אני", "אביא", "לישת'", "ועריכתה"]
def context55bp3 : List String := ["וכל", "מעשה", "יחידי", "שבה", "לאיתויי", "קיטוף", "שהוא", "מעשה", "יחידי", "וחייבין", "עליה", "בפני", "עצמה"]
def context55bp4 : List String := ["אנן", "מחלקם", "קאמרינן"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph12

def stages (knead shape bake : Bool) :=
  knead.toNat + shape.toNat + bake.toNat
def applies (includesPortion portion : Bool) := !portion || includesPortion

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 38).take 2 = ["ריש", "לקיש"]) else
  false

theorem individualSteps (k s : Bool) :
    ((words.drop 5).take 3 = ["ומשמרן", "שלא", "יחמיצו"] ∧
     (words.drop 26).take 7 = ["וחייב", "על", "לישתה", "ועל", "עריכתה", "ועל", "אפייתה"]) ∧
    (stages k s true = stages k s false + 1 ∧ (stages k s true = 3 ↔ k = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

theorem portion (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (context55bp4.drop 0).take 3 = ["אנן", "מחלקם", "קאמרינן"] ∧
     (words.drop 45).take 9 = ["לא", "תאפה", "חמץ", "חלקם", "אפילו", "חלקם", "לא", "תאפה", "חמץ"]) ∧
    (applies true p ≠ applies false p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem oneOrMany (n : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (context55bp1.drop 18).take 8 = ["יכול", "לא", "יהא", "חייב", "אלא", "אחת", "על", "כולם"] ∧
     (context55bp2.drop 7).take 6 = ["מה", "אפייה", "מיוחדת", "שהיא", "מעשה", "יחידי"] ∧
     (context55bp3.drop 4).take 2 = ["לאיתויי", "קיטוף"] ∧
     (words.drop 58).take 5 = ["האי", "מיבעי", "ליה", "לכדתניא", "לא"]) ∧
    (n ≠ min 1 n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SeparateActsOfLeavening
