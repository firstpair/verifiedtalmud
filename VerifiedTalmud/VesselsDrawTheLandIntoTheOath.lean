import VerifiedTalmud.Catalog
/-! 38b:18. Fix a combined claim and test partial admission of the movables alone. Land cannot supply that trigger. Assume the remaining oath conditions and one contested parcel. Split the vessel count into admitted and denied portions. -/
namespace Talmud.VesselsDrawTheLandIntoTheOath
open Catalog

def words : List String := ["טענו", "כלים", "וקרקעות", "והודה", "בכלים", "וכפר", "בקרקעות", "בקרקעות", "וכפר", "בכלים", "פטור", "הודה", "במקצת", "הקרקעות", "פטור", "במקצת", "הכלים", "חייב", "שהנכסים", "שאין", "להן", "אחריות", "זוקקין", "את", "הנכסים", "שיש", "להן", "אחריות", "לישבע", "עליהן"]

abbrev vesselTrigger (claimed admitted : Nat) := 0 < admitted ∧ admitted < claimed
abbrev extendsToLand (claimed admitted disputedLand : Nat) := vesselTrigger claimed admitted ∧ 0 < disputedLand

theorem textualCase (c : Nat) :
    ((words.drop 3).take 8 = ["והודה", "בכלים", "וכפר", "בקרקעות", "בקרקעות", "וכפר", "בכלים", "פטור"] ∧
     (words.drop 11).take 4 = ["הודה", "במקצת", "הקרקעות", "פטור"]) ∧
    (¬ vesselTrigger c c ∧ ¬ vesselTrigger c 0) := by
  refine ⟨by decide, ?_⟩
  unfold vesselTrigger
  omega

theorem consequence (a d : Nat) :
    ((words.drop 15).take 3 = ["במקצת", "הכלים", "חייב"] ∧
     (words.drop 22).take 8 = ["זוקקין", "את", "הנכסים", "שיש", "להן", "אחריות", "לישבע", "עליהן"]) ∧
    (extendsToLand (a+d) a 1 ↔ 0 < a ∧ 0 < d) := by
  refine ⟨by decide, ?_⟩
  unfold extendsToLand vesselTrigger
  omega

end Talmud.VesselsDrawTheLandIntoTheOath
