import VerifiedTalmud.Catalog
/-! 7a:1, 7a:7, 7a:10. Assume a fixed-time communal service and corpse impurity. Compare allowance even with pure priests available to allowance only in their absence. An individual offering lies outside the proposed public dispensation regardless of a fixed time. That leaves the distinction between inadvertence and intent open there. Use just the three alternatives in the objection. Excluding improper intent and leftover status leaves impurity, which the continuation presents as a challenge to Rav Sheshet. -/
namespace Talmud.ImpurityThePublicAndTheFrontplate
open Catalog

def paragraph1 : List String := ["דכל", "טומאת", "מת", "בציבור", "רחמנא", "שרייה"]
def paragraph7 : List String := ["מיתיבי", "דם", "שנטמא", "וזרקו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה", "כי", "תניא", "ההיא", "דיחיד"]
def paragraph10 : List String := ["מיתיבי", "(שמות", "כח,", "לח)", "ונשא", "אהרן", "את", "עון", "הקדשים", "וכי", "איזה", "עון", "הוא", "נושא", "אם", "עון", "פיגול", "הרי", "כבר", "נאמר", "לא", "ירצה", "ואם", "עון", "נותר", "הרי", "כבר", "נאמר", "לא", "יחשב"]
def context6bp9 : List String := ["איכא", "דאמרי", "אפי'", "היכא", "דאיכא", "טהורין", "וטמאין", "בההוא", "בית", "אב", "פליג", "רב", "נחמן", "ואמר", "עבדי", "נמי", "טמאין"]
def context7ap2 : List String := ["אמר", "רב", "ששת", "מנא", "אמינא", "לה", "דתניא", "היה", "עומד", "ומקריב", "מנחת", "העומר", "ונטמאת", "בידו", "אומר", "ומביאין", "אחרת", "תחתיה", "ואם", "אין", "שם", "אלא", "היא", "אומרין", "לו", "הוי", "פקח", "ושתוק"]
def context7bp1 : List String := ["הא", "אינו", "נושא", "אלא", "עון", "טומאה", "שהותרה", "מכללה", "בציבור", "וקשיא", "לרב", "ששת", "תנאי", "היא", "דתניא", "ציץ", "בין", "שישנו", "על", "מצחו", "בין", "שאינו", "על", "מצחו", "מרצה", "דברי", "רבי", "שמעון"]
def words : List String := paragraph1 ++ paragraph7 ++ paragraph10

inductive Fault where
  | intent | leftover | impurity
  deriving DecidableEq
def permitted (community fixedTime : Bool) := community && fixedTime
def remains (fault : Fault) := decide (fault ≠ .intent ∧ fault ≠ .leftover)

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context6bp9.drop 11).take 2 = ["רב", "נחמן"]) else
  if p = «rav-sheshet» then decide ((context7ap2.drop 0).take 3 = ["אמר", "רב", "ששת"]) else
  if p = «aaron» then decide ((words.drop 23).take 2 = ["ונשא", "אהרן"]) else
  false

theorem availabilityOfAlternatives (alternatives : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 6 = ["דכל", "טומאת", "מת", "בציבור", "רחמנא", "שרייה"]) ∧
    (permitted true true ≠ (permitted true true && !alternatives) ↔ alternatives = true) := by
  refine ⟨by decide, ?_⟩
  cases alternatives <;> decide

theorem anIndividualOffering (t : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 12).take 7 = ["במזיד", "לא", "הורצה", "כי", "תניא", "ההיא", "דיחיד"]) ∧
    (permitted false t = false ∧ (permitted true t ≠ permitted false t ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem theRemainingFault (f : Fault) :
    (inPassage «aaron» = true ∧
     inPassage «rav-sheshet» = true ∧
     (context7bp1.drop 0).take 6 = ["הא", "אינו", "נושא", "אלא", "עון", "טומאה"] ∧
     (context7bp1.drop 9).take 3 = ["וקשיא", "לרב", "ששת"] ∧
     (words.drop 23).take 5 = ["ונשא", "אהרן", "את", "עון", "הקדשים"]) ∧
    (remains f = true ↔ f = .impurity) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ImpurityThePublicAndTheFrontplate
