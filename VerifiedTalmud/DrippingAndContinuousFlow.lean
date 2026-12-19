import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10b:8. In the rejected segmentation model, counting one separate sighting per day would give seven for seven days. The challenge concerns what counts as continuous. The correction to Rav Shimi bar Ḥiyya groups uninterrupted dripping with a steady flow. In the model any positive span of such flow is a single sighting. -/
namespace Talmud.DrippingAndContinuousFlow
open Catalog

def words : List String := ["מכלל", "דשופעת", "(נמי)", "כי", "נהרא", "אלא", "אימא", "אינה", "אלא", "כשופעת"]

def context10bp7 : List String := ["אמר", "רב", "שימי", "בר", "חייא", "מדלפת", "אינה", "כרואה", "והא", "קחזיא", "אימא", "אינה", "כשופעת", "אלא", "כפוסקת"]
def context10bp6 : List String := ["אלא", "תינוקת", "שלא", "הגיע", "זמנה", "לראות", "ושופעת", "כל", "ז'", "אינה", "אלא", "ראיה", "אחת"]
def sightings (uninterrupted : Bool) (days : Nat) :=
  if uninterrupted then min 1 days else days
def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-hiyya» then decide ((context10bp7.drop 1).take 4 = ["רב", "שימי", "בר", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 0).take 5 = ["מכלל", "דשופעת", "(נמי)", "כי", "נהרא"]) ∧
    (((context10bp7.drop 5).take 3 = ["מדלפת", "אינה", "כרואה"] ∧ (context10bp6.drop 6).take 7 = ["ושופעת", "כל", "ז'", "אינה", "אלא", "ראיה", "אחת"]) ∧ (sightings false 7 = 7 ∧ sightings true 7 = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (days : Nat) :
    (inPassage «rav-shimi-b-hiyya» = true ∧
     (words.drop 5).take 5 = ["אלא", "אימא", "אינה", "אלא", "כשופעת"]) ∧
    (((context10bp7.drop 5).take 3 = ["מדלפת", "אינה", "כרואה"] ∧ (context10bp6.drop 6).take 7 = ["ושופעת", "כל", "ז'", "אינה", "אלא", "ראיה", "אחת"]) ∧ (sightings true days = 1 ↔ 0 < days)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold sightings
  simp
  omega

end Talmud.DrippingAndContinuousFlow
