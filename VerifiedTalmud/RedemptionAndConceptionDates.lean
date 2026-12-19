import VerifiedTalmud.Catalog
/-! 15b:1, 15b:2, 15b:13. Compare only redemption for feeding dogs. The first reading bars it. The alternative uses the verse for when eating begins instead. Assume no simultaneous events. For the intermediate offspring case, conception precedes redemption and birth follows it. Neither endpoint on its own determines that case. In the baraita supporting Rav Sheshet, the earlier group has an exemption for outside slaughter. For the later group the continuation adds milk to what remains prohibited. Test only the outside-slaughter contrast. -/
namespace Talmud.RedemptionAndConceptionDates
open Catalog

def paragraph1 : List String := ["איכא", "דאמרי", "(דברים", "יב,", "טו)", "תזבח", "ואכלת", "אין", "לך", "בהן", "היתר", "אכילה", "אלא", "משעת", "זביחה", "ואילך", "אבל", "פודין", "את", "הקדשים", "להאכילן", "לכלבים", "ה\"נ", "דאמר:"]
def paragraph2 : List String := ["וולדן", "וחלבן", "אסור", "לאחר", "פדיונן:", "היכי", "דמי", "אילימא", "דאיעבר", "ואיתיליד", "לאחר", "פדיונן", "אמאי", "ולד", "צבי", "ואיל", "נינהו", "אלא", "דאיעבר", "לפני", "פדיונן", "ואיתיליד", "לאחר", "פדיונן", "הא", "לפני", "פדיונן", "מיקדש", "נמי", "קדשי"]
def paragraph13 : List String := ["כללו", "של", "דבר", "דרישא", "לאתויי", "שוחטן", "בחוץ", "דפטור", "כללו", "של", "דבר", "דסיפא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph13
def context15ap20 : List String := ["ואינן", "יוצאין", "לחולין:", "מנא", "הני", "מילי", "דת\"ר", "(דברים", "יב", "טו)", "תזבח", "ולא", "גיזה", "בשר", "ולא", "חלב", "ואכלת", "ולא", "לכלביך", "מכאן", "שאין", "פודין", "את", "הקדשים", "להאכילן", "לכלבים"]
def context15bp9 : List String := ["תניא", "כוותיה", "דרב", "ששת", "קדשים", "שקדם", "מום", "קבוע", "להקדישן", "ונפדו", "חייבין", "בבכורה", "ובמתנות", "בין", "לפני", "פדיונן", "בין", "לאחר", "פדיונן", "הגוזז", "והעובד", "בהן", "אינו", "סופג", "את", "הארבעים", "בין", "לפני", "פדיונן", "בין", "לאחר", "פדיונן", "אין", "עושין", "תמורה"]
def context16ap1 : List String := ["לאתויי", "חלבו"]
def forDogs (alt : Bool) := alt
def spans (start born redeemed : Nat) := decide (start < redeemed ∧ redeemed < born)
def exempt (blemishFirst outside : Bool) := blemishFirst && outside
def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context15bp9.drop 0).take 4 = ["תניא", "כוותיה", "דרב", "ששת"]) else
  false

theorem alternative  :
    ((words.drop 16).take 6 = ["אבל", "פודין", "את", "הקדשים", "להאכילן", "לכלבים"]) ∧
    (((context15ap20.drop 16).take 3 = ["ואכלת", "ולא", "לכלביך"]) ∧ (forDogs false ≠ forDogs true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem birth (a b r : Nat) :
    ((words.drop 42).take 6 = ["דאיעבר", "לפני", "פדיונן", "ואיתיליד", "לאחר", "פדיונן"]) ∧
    (spans a b r = true ↔ r ∈ List.range b ∧ a < r) := by
  refine ⟨by decide, ?_⟩
  simp [spans, List.mem_range, and_comm]

theorem twoGeneralities  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 58).take 4 = ["לאתויי", "שוחטן", "בחוץ", "דפטור"] ∧
     (words.drop 62).take 4 = ["כללו", "של", "דבר", "דסיפא"]) ∧
    (((context16ap1.drop 0).take 2 = ["לאתויי", "חלבו"]) ∧ (exempt true true = true ∧ exempt false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedemptionAndConceptionDates
