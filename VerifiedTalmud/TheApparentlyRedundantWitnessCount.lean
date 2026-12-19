import VerifiedTalmud.Catalog
/-! 165b:1. Complete the question from the preceding side. Counting signatures alone, the paired cases have the same shortage even with one extra signature on the tied document. The answer compares the legal force of the two specified defects. Assume that comparison and restrict attention to the numerical requirement, without deciding combinations with oral testimony. -/
namespace Talmud.TheApparentlyRedundantWitnessCount
open Catalog

def words : List String := ["מתניתין"]

def context165ap13 : List String := ["אלא", "קשיא"]
def context165ap10 : List String := ["[פשוט", "שכתוב", "בו", "עד", "אחד", "כו']:", "בשלמא", "מקושר", "שכתוב", "בו", "שני", "עדים", "פסול", "איצטריך", "סלקא", "דעתך", "אמינא", "הואיל", "ובעלמא", "כשר", "הכא", "נמי", "כשר", "קמ\"ל", "דפסול", "אלא", "פשוט", "שכתוב", "בו", "עד", "אחד", "פשיטא"]
def context165bp2 : List String := ["הא", "קא", "משמע", "לן", "דשנים", "במקושר", "כעד", "אחד", "בפשוט", "מה", "התם", "פסולא", "דאורייתא", "אף", "הכא", "נמי", "פסולא", "דאורייתא"]
def shortage (tied : Bool) (n : Nat) := (if tied then 3 else 2) - n

theorem textualCase (n : Nat) :
    ((words.drop 0).take 1 = ["מתניתין"]) ∧
    (((context165ap13.drop 0).take 2 = ["אלא", "קשיא"] ∧ (context165ap10.drop 25).take 7 = ["אלא", "פשוט", "שכתוב", "בו", "עד", "אחד", "פשיטא"] ∧ (context165bp2.drop 4).take 5 = ["דשנים", "במקושר", "כעד", "אחד", "בפשוט"]) ∧ (shortage true (n+1) = shortage false n ∧ shortage false 1 = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [shortage]
  <;> omega

theorem consequence (n : Nat) :
    ((words.drop 0).take 1 = ["מתניתין"]) ∧
    (((context165bp2.drop 4).take 5 = ["דשנים", "במקושר", "כעד", "אחד", "בפשוט"] ∧ (context165bp2.drop 9).take 9 = ["מה", "התם", "פסולא", "דאורייתא", "אף", "הכא", "נמי", "פסולא", "דאורייתא"]) ∧ ((shortage false n = 0 ∧ shortage true n > 0) ↔ n = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [shortage]
  <;> omega

end Talmud.TheApparentlyRedundantWitnessCount
