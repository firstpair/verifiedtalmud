import VerifiedTalmud.Catalog
/-! 19b:5. Use an ordered seasonal scale with the Passover cutoff for trees and the later Sukkot cutoff for reservoirs. Assume no shortage of drinking water and use the relevant district. For the Monday, Thursday, Monday sequence described next, lack of drinking water removes the seasonal limit while retaining the territorial restriction. -/
namespace Talmud.AppealsForTreesAndDrinkingWater
open Catalog

def words : List String := ["ת\"ר", "מתריעין", "על", "האילנות", "בפרוס", "הפסח", "על", "הבורות", "ושיחין", "ומערות", "אפילו", "בפרוס", "החג", "ועל", "כולן", "אם", "אין", "להן", "מים", "לשתות", "מתריעין", "עליהן", "מיד"]
def context19bp6 : List String := ["ואיזהו", "מיד", "שלהן", "שני", "וחמישי", "ושני", "ועל", "כולן", "אין", "מתריעין", "עליהן", "אלא", "באפרכיא", "שלהן"]


def appeal (locality thirsty : Bool) (day limit : Nat) :=
  locality && (thirsty || decide (day ≤ limit))

theorem twoSeasons (p s d : Nat) :
    ((words.drop 1).take 5 = ["מתריעין", "על", "האילנות", "בפרוס", "הפסח"]) ∧
    (appeal true false d s = true ∧ appeal true false d p = false ↔ p < d ∧ d ≤ s) := by
  refine ⟨by decide, ?_⟩
  simp [appeal] <;> omega

theorem immediateMeans (district : Bool) (d l : Nat) :
    ((context19bp6.drop 3).take 3 = ["שני", "וחמישי", "ושני"] ∧
     (context19bp6.drop 11).take 3 = ["אלא", "באפרכיא", "שלהן"] ∧
     (words.drop 15).take 8 = ["אם", "אין", "להן", "מים", "לשתות", "מתריעין", "עליהן", "מיד"]) ∧
    (appeal district true d l = district) := by
  refine ⟨by decide, ?_⟩
  simp [appeal]

end Talmud.AppealsForTreesAndDrinkingWater
