import VerifiedTalmud.Catalog
/-! 30a:1, 30a:9, 30a:10. Assume equal branch weights and read the bridge remark as a strict overload by three. This bounds the weight of one from below without asserting that two branches fit. Use the four chambers in this description with the lambs at its northwest corner. The other three functions do not satisfy that instruction. The continuation specifies a gold cup after the ninety-three vessels and a further inspection by torchlight. Hold the earlier inspection fixed and test completion of the stated sequence. -/
namespace Talmud.WhiteFigsAndTheMorningLamb
open Catalog

def paragraph1 : List String := ["ושייפי", "להו", "בחבלא", "דצבתא", "דסריך", "עליה", "בזרא", "וקברי", "היכא", "דמסיק", "ימא", "שירטון", "קורה", "עבדא", "פירי", "לא", "עבדא", "ותלת", "בריכי", "מינייהו", "לא", "מחזקה", "להו", "גמלא:"]
def paragraph9 : List String := ["אמר", "להן", "צאו", "והביאו", "(לי", "והוציאו)", "טלה", "מלשכת", "הטלאים", "והרי", "לשכת", "הטלאים", "נתונה", "במקצוע", "צפונית", "מערבית", "ארבע", "לשכות", "היו", "שם", "אחת", "לשכת", "הטלאים", "ואחת", "לשכת", "החותמות", "ואחת", "לשכת", "בית", "המוקד", "ואחת", "לשכה", "שעושין", "בה", "לחם", "הפנים"]
def paragraph10 : List String := ["נכנסו", "ללשכת", "הכלים", "הוציאו", "משם", "תשעים", "ושלשה", "כלי", "כסף", "וכלי", "זהב", "השקו", "את", "התמיד", "בכוס"]
def context29bp10 : List String := ["ומי", "איכא", "תאנה", "דלא", "עבדא", "פירא", "אין", "כדרחבה", "דאמר", "רחבה", "מייתי", "תאיני", "חיורתא"]
def context30bp1 : List String := ["של", "זהב", "אע\"פ", "שהוא", "מבוקר", "מבערב", "מבקרין", "אותו", "לאור", "אבוקות"]
def words : List String := paragraph1 ++ paragraph9 ++ paragraph10

inductive Room where
  | lambs | seals | hearth | bread
  deriving DecidableEq
def fetch (r : Room) := decide (r = .lambs)
def checkedAgain (prior torch : Bool) := prior && torch

def inPassage (p : Person) : Bool :=
  if p = «rahava» then decide ((context29bp10.drop 8).take 2 = ["דאמר", "רחבה"]) else
  false

theorem loadTest (capacity w : Nat) :
    (inPassage «rahava» = true ∧
     (words.drop 12).take 12 = ["קורה", "עבדא", "פירי", "לא", "עבדא", "ותלת", "בריכי", "מינייהו", "לא", "מחזקה", "להו", "גמלא:"]) ∧
    (capacity < w + w + w → capacity / 3 < w ∧ capacity < 4*w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem lambChamber (r : Room) :
    ((words.drop 34).take 6 = ["לשכת", "הטלאים", "נתונה", "במקצוע", "צפונית", "מערבית"] ∧
     (words.drop 40).take 4 = ["ארבע", "לשכות", "היו", "שם"]) ∧
    (fetch r = true ↔ r ≠ .seals ∧ r ≠ .hearth ∧ r ≠ .bread) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem eveningAndMorning (t : Bool) :
    ((context30bp1.drop 0).take 2 = ["של", "זהב"] ∧
     (context30bp1.drop 2).take 8 = ["אע\"פ", "שהוא", "מבוקר", "מבערב", "מבקרין", "אותו", "לאור", "אבוקות"] ∧
     (words.drop 65).take 10 = ["תשעים", "ושלשה", "כלי", "כסף", "וכלי", "זהב", "השקו", "את", "התמיד", "בכוס"]) ∧
    (checkedAgain true t ≠ true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.WhiteFigsAndTheMorningLamb
