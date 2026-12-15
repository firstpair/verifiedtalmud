import VerifiedTalmud.Catalog
/-! 6a:8–10. The number is the distance from the impurity, the flag the concern not to lose land of Israel. Because of that concern the marker stands at the site itself. Month 12 is Adar. On the first of Adar the court proclaims about the shekels and diverse kinds, which is why going out on the intermediate days seems to contradict it. -/
namespace Talmud.MarkerAtTheImpuritySite
open Catalog

def paragraph8 : List String := ["דאמר", "מר", "אין", "מרחיקין", "ציון", "ממקום", "טומאה", "שלא", "להפסיד", "את", "א\"י:"]
def paragraph9 : List String := ["ויוצאין", "אף", "על", "הכלאים:"]
def paragraph10 : List String := ["ואכלאים", "בחולו", "של", "מועד", "נפקינן", "ורמינהו", "באחד", "באדר", "משמיעין", "על", "השקלים", "ועל", "הכלאים"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev markerAt (distance : Nat) (avoidLoss : Bool) : Nat := if avoidLoss then 0 else distance
abbrev proclaimDay (month day : Nat) : Bool := decide (month = 12) && decide (day = 1)

theorem textualCase (d : Nat) :
    ((words.drop 2).take 5 = ["אין", "מרחיקין", "ציון", "ממקום", "טומאה"]) ∧
    (markerAt d true = 0) := by
  refine ⟨by decide, ?_⟩
  simp [markerAt]

theorem consequence (d : Nat) :
    ((words.drop 21).take 7 = ["באחד", "באדר", "משמיעין", "על", "השקלים", "ועל", "הכלאים"]) ∧
    (d = 1 → proclaimDay 12 d = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

end Talmud.MarkerAtTheImpuritySite
