import VerifiedTalmud.Catalog
/-! 102b:17, 102b:18, 102b:19. Use ordinal scores for a priest’s own scope and the household’s access. The two offerings exchange one unit of personal scope for one of household access. Equal weights tie the two claims. The sin offering has the larger personal scope. Weighting that consideration more heavily yields exactly the proposed ranking. This comparison alone does not distribute any meat. Give household access greater weight. The comparison then favors the peace offering, explaining the need for the following independent proof about the priest who sprinkles. -/
namespace Talmud.TheBreastAndThighClaim
open Catalog

def paragraph17 : List String := ["אמר", "ליה", "תן", "לי", "מחזה", "ושוק", "ואוכל"]
def paragraph18 : List String := ["אמר", "ליה", "ומה", "במקום", "שיפה", "כחך", "בחטאתך", "דחיתיך", "[מחטאת", "ישראל]", "(מחזה", "ושוק)", "מקום", "שהורע", "כחך", "בשלמים", "שאין", "לך", "בהן", "אלא", "חזה", "ושוק", "אינו", "דין", "שאדיחך"]
def paragraph19 : List String := ["מה", "אם", "דחיתני", "מחטאת", "שכן", "הורע", "כחי", "אצל", "נשיי", "ועבדיי", "תדחיני", "מחזה", "ושוק", "שכן", "יפה", "כחי", "אצל", "נשיי", "ועבדיי"]
def context102bp9 : List String := ["אמר", "רבא", "האי", "דינא", "מרבי", "אלעזר", "ברבי", "שמעון", "גמירנא", "דאמר", "בבית", "הכסא", "דנתה", "בא", "טבול", "יום", "ואמר", "תן", "לי", "ממנחה", "ואוכל"]
def context102bp20 : List String := ["הרי", "הוא", "אומר", "(ויקרא", "ז,", "יד)", "לכהן", "הזורק", "את", "דם", "השלמים", "לו", "יהיה", "בא", "זרוק", "ואכול"]
def words : List String := paragraph17 ++ paragraph18 ++ paragraph19

def allows (personal household : Nat) (weights : Nat × Nat) :=
  personal * weights.1 + household * weights.2
def sin (w : Nat × Nat) := allows 2 0 w
def peace (w : Nat × Nat) := allows 1 1 w

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context102bp9.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((context102bp9.drop 4).take 4 = ["מרבי", "אלעזר", "ברבי", "שמעון"]) else
  false

theorem objectsClaimed (w : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 2).take 5 = ["תן", "לי", "מחזה", "ושוק", "ואוכל"]) ∧
    (sin (w,w) = peace (w,w)) := by
  refine ⟨by decide, ?_⟩
  simp [sin, peace, allows] <;> omega

theorem lessForThePriest (p h : Nat) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 19).take 10 = ["מקום", "שהורע", "כחך", "בשלמים", "שאין", "לך", "בהן", "אלא", "חזה", "ושוק"]) ∧
    (peace (p,h) < sin (p,h) ↔ h < p) := by
  refine ⟨by decide, ?_⟩
  simp [sin, peace, allows] <;> omega

theorem familyCounterweight (p h : Nat) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (context102bp20.drop 13).take 3 = ["בא", "זרוק", "ואכול"] ∧
     (words.drop 45).take 6 = ["שכן", "יפה", "כחי", "אצל", "נשיי", "ועבדיי"]) ∧
    (sin (p,h) < peace (p,h) ↔ p < h) := by
  refine ⟨by decide, ?_⟩
  simp [sin, peace, allows] <;> omega

end Talmud.TheBreastAndThighClaim
