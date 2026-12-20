import VerifiedTalmud.Catalog
/-! 26b:4–5, 26b:8. Damage risk from display to guests supplies an independent veto. Compare the rule with a test looking only at the purpose of airing. Use the first baraita’s two oven remedies. Keep the separate dispute of Rabbi Yehuda HaNasi and the Sages over the loaf tied to active heat versus coals. Either remedy can occur with agreement on the coals. -/
namespace Talmud.RiskToTheGarmentAndTheFirstFiring
open Catalog

def paragraph4 : List String := ["ת\"ש", "אבידה", "לא", "ישטחנה", "לא", "על", "גבי", "מטה", "ולא", "על", "גבי", "מגוד", "לצורכו", "אבל", "שוטחה", "לצורכה", "על", "גבי", "מטה", "ועל", "גבי", "מגוד", "נזדמנו", "לו", "אורחין", "לא", "ישטחנה", "לא", "על", "גבי", "מטה", "ולא", "על", "גבי", "מגוד", "בין", "לצורכה", "בין", "לצורכו"]
def paragraph5 : List String := ["שאני", "התם", "דקלי", "לה", "אי", "משום", "עינא", "בישא", "אי", "משום", "גנבי"]
def paragraph8 : List String := ["ולא", "יסיק", "בו", "וכו':", "ת\"ר", "תנור", "שהסיקו", "בקליפי", "ערלה", "או", "בקשין", "של", "כלאי", "הכרם", "חדש", "יותץ", "ישן", "יוצן"]
def context26bp9 : List String := ["אפה", "בו", "את", "הפת", "רבי", "אומר", "הפת", "אסורה", "וחכמים", "אומרים", "הפת", "מותרת", "בישלה", "על", "גבי", "גחלים", "דברי", "הכל", "מותר"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph8

inductive Repair where
  | breakDown | cool
  deriving DecidableEq
def maySpread (forItem guests : Bool) := forItem && !guests
def oven (newly : Bool) := if newly then Repair.breakDown else Repair.cool
def breadDispute (liveHeat : Bool) := liveHeat

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((context26bp9.drop 4).take 4 = ["רבי", "אומר", "הפת", "אסורה"]) else
  false

theorem guestRisk (g r : Bool) :
    ((words.drop 22).take 5 = ["נזדמנו", "לו", "אורחין", "לא", "ישטחנה"] ∧
     (words.drop 43).take 7 = ["אי", "משום", "עינא", "בישא", "אי", "משום", "גנבי"]) ∧
    (maySpread g r ≠ g ↔ g = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

theorem ovenAndLoaf (n h : Bool) :
    (inPassage «rabi» = true ∧
     (context26bp9.drop 12).take 7 = ["בישלה", "על", "גבי", "גחלים", "דברי", "הכל", "מותר"] ∧
     (words.drop 55).take 13 = ["תנור", "שהסיקו", "בקליפי", "ערלה", "או", "בקשין", "של", "כלאי", "הכרם", "חדש", "יותץ", "ישן", "יוצן"]) ∧
    ((oven n = .breakDown ∧ breadDispute h = false) ↔ n = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases h <;> decide

end Talmud.RiskToTheGarmentAndTheFirstFiring
