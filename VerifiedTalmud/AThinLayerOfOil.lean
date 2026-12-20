import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 94a:15, 94a:20, 94a:21. The passage warns against relying on an unrepresentative surface. Represent the recipient as expecting oil whenever oil is visible. The baraita is attributed in the following discussion to Rabbi Eliezer ben Yaakov. The model isolates the mismatch that precedes the invitation. Distinguish misleading the immediate buyer from the risk to a later purchaser. Counting live concerns leaves exactly one when the two facts differ. Removing just the first need not remove both. The continuation gives a different pair for an intermediary purchasing meat. The money might be withheld and the goods might be unsuitable. The stated pair is exhausted only when neither concern is present. -/
namespace Talmud.AThinLayerOfOil
open Catalog

def paragraph15 : List String := ["ולא", "ישגר", "אדם", "לחבירו", "חבית", "של", "יין", "ושמן", "צף", "על", "פיה", "ומעשה", "באחד", "ששיגר", "לחבירו", "חבית", "של", "יין", "ושמן", "צף", "על", "פיה", "והלך", "וזימן", "עליה", "אורחין", "ונכנסו", "מצאה", "שהיא", "של", "יין", "וחנק", "את", "עצמו"]
def paragraph20 : List String := ["ומפני", "ב'", "דברים", "אמרו", "אין", "מוכרין", "נבילות", "וטרפות", "לעובד", "כוכבים", "אחד", "מפני", "שמתעהו", "ואחד", "שמא", "יחזור", "וימכרנה", "לישראל", "אחר"]
def paragraph21 : List String := ["ולא", "יאמר", "אדם", "לעובד", "כוכבים", "קח", "לי", "בדינר", "זה", "בשר", "מפני", "ב'", "דברים"]
def context94ap18 : List String := ["א\"ר", "אליעזר", "בן", "יעקב", "על", "דבר", "זה", "נהרגו", "ג'", "נפשות", "מישראל", "מאי", "קמ\"ל", "דכולה", "ר\"א", "בן", "יעקב", "היא"]
def context94bp1 : List String := ["אחד", "מפני", "האנסין", "ואחד", "שמא", "מוכרין", "לו", "נבלות", "וטרפות"]
def words : List String := paragraph15 ++ paragraph20 ++ paragraph21

def surface (oilLayer oilInside : Bool) := oilLayer || oilInside
def grounds (first second : Bool) := first.toNat + second.toNat

def inPassage (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-chullin-94a» then decide ((context94ap18.drop 1).take 3 = ["אליעזר", "בן", "יעקב"]) else
  false

theorem contents (layer contents : Bool) :
    (inPassage «eliezer-ben-yaakov-chullin-94a» = true ∧
     (context94ap18.drop 13).take 5 = ["דכולה", "ר\"א", "בן", "יעקב", "היא"] ∧
     (words.drop 4).take 7 = ["חבית", "של", "יין", "ושמן", "צף", "על", "פיה"] ∧
     (words.drop 22).take 4 = ["והלך", "וזימן", "עליה", "אורחין"]) ∧
    (surface layer contents ≠ contents ↔ layer = true ∧ contents = false) := by
  refine ⟨by decide, ?_⟩
  cases layer <;> cases contents <;> decide

theorem sale (misleading resale : Bool) :
    ((words.drop 44).take 9 = ["אחד", "מפני", "שמתעהו", "ואחד", "שמא", "יחזור", "וימכרנה", "לישראל", "אחר"]) ∧
    ((grounds misleading resale = 1 ↔ misleading ≠ resale) ∧ grounds false true = 1) := by
  refine ⟨by decide, ?_⟩
  cases misleading <;> cases resale <;> decide

theorem purchase (money goods : Bool) :
    ((context94bp1.drop 0).take 9 = ["אחד", "מפני", "האנסין", "ואחד", "שמא", "מוכרין", "לו", "נבלות", "וטרפות"] ∧
     (words.drop 58).take 8 = ["קח", "לי", "בדינר", "זה", "בשר", "מפני", "ב'", "דברים"]) ∧
    (grounds money goods = 0 ↔ money = false ∧ goods = false) := by
  refine ⟨by decide, ?_⟩
  cases money <;> cases goods <;> decide

end Talmud.AThinLayerOfOil
