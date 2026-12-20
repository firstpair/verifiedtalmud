import VerifiedTalmud.Catalog
/-! 101b:21. Count whole years of the five-year obligation, holding the agreement in force. Years beyond the term do not extend it. Rabbi Yoḥanan and Reish Lakish disagree about the writing’s force. Rav Giddel’s special marriage stipulation supplies an independent ground. If present, the outcome no longer distinguishes their positions. -/
namespace Talmud.FiveYearsByStipulation
open Catalog

def words : List String := ["תנן", "הנושא", "את", "האשה", "ופסקה", "עמו", "לזון", "את", "בתה", "חמש", "שנים", "חייב", "לזונה", "חמש", "שנים", "מאי", "לאו", "כי", "האי", "גוונא"]
def context101bp20 : List String := ["לעולם", "דלא", "קאמר", "להו", "אתם", "עדיי", "והכא", "במאי", "עסקינן", "דא\"ל", "חייב", "אני", "לך", "מנה", "בשטר", "רבי", "יוחנן", "אמר", "חייב", "אלימא", "מילתא", "דשטרא", "כמאן", "דאמר", "להו", "אתם", "עדים", "דמי", "ר\"ל", "אמר", "פטור", "לא", "אלימא", "מילתא", "דשטרא"]
def context102ap1 : List String := ["לא", "בשטרי", "פסיקתא", "וכדרב", "גידל"]
def context102ap2 : List String := ["דאמר", "רב", "גידל", "אמר", "רב", "כמה", "אתה", "נותן", "לבנך", "כך", "וכך", "וכמה", "אתה", "נותן", "לבתך", "כך", "וכך", "עמדו", "וקידשו", "קנו", "הן", "הן", "הדברים", "הנקנין", "באמירה"]


def effective (writingSuffices stipulation : Bool) := writingSuffices || stipulation
def yearsDue (elapsed : Nat) := 5 - elapsed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context101bp20.drop 15).take 4 = ["רבי", "יוחנן", "אמר", "חייב"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context101bp20.drop 28).take 3 = ["ר\"ל", "אמר", "פטור"]) else
  if p = «rav-giddel» then decide ((context102ap1.drop 3).take 2 = ["וכדרב", "גידל"]) else
  false

theorem term (t : Nat) :
    ((words.drop 4).take 11 = ["ופסקה", "עמו", "לזון", "את", "בתה", "חמש", "שנים", "חייב", "לזונה", "חמש", "שנים"]) ∧
    (min t 5 + yearsDue t = 5 ∧ (0 < yearsDue t ↔ t < 5)) := by
  refine ⟨by decide, ?_⟩
  unfold yearsDue
  omega

theorem objection (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-giddel» = true ∧
     (context102ap1.drop 0).take 3 = ["לא", "בשטרי", "פסיקתא"] ∧
     (context102ap2.drop 20).take 5 = ["הן", "הן", "הדברים", "הנקנין", "באמירה"] ∧
     (words.drop 15).take 5 = ["מאי", "לאו", "כי", "האי", "גוונא"]) ∧
    (effective true s = effective false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FiveYearsByStipulation
