import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 41b:10–11. The flags mark an object of a commandment and worry about dropping it. Mar bar Ameimar reports that his father prayed with the species in hand. Count the knife, the bowl, the loaf and the money. -/
namespace Talmud.PrayingWithTheLulavInHand
open Catalog

def paragraph10 : List String := ["א\"ל", "מר", "בר", "אמימר", "לרב", "אשי", "אבא", "צלויי", "קא", "מצלי", "ביה", "מיתיבי", "לא", "יאחז", "אדם", "תפילין", "בידו", "וספר", "תורה", "בחיקו", "ויתפלל", "ולא", "ישתין", "בהן", "מים", "ולא", "יישן", "בהן", "לא", "שינת", "קבע", "ולא", "שינת", "עראי"]
def paragraph11 : List String := ["ואמר", "שמואל", "סכין", "וקערה", "ככר", "ומעות", "הרי", "אלו", "כיוצא", "בהן", "התם", "לאו", "מצוה", "נינהו", "וטריד", "בהו", "הכא", "מצוה", "נינהו", "ולא", "טריד", "בהו"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayPrayHolding (commandmentObject preoccupied : Bool) := commandmentObject && !preoccupied

def inPassage (p : Person) : Bool :=
  if p = «mar-b-ameimar» then decide ((words.drop 1).take 3 = ["מר", "בר", "אמימר"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 2 = ["לרב", "אשי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 34).take 2 = ["ואמר", "שמואל"]) else
  false

theorem textualCase (c p : Bool) :
    (inPassage «mar-b-ameimar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 6).take 5 = ["אבא", "צלויי", "קא", "מצלי", "ביה"]) ∧
    (mayPrayHolding c p = true ↔ c = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence (k b l m : Nat) :
    (inPassage «mar-b-ameimar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 36).take 4 = ["סכין", "וקערה", "ככר", "ומעות"]) ∧
    (k = 1 → b = 1 → l = 1 → m = 1 → k + b + l + m = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PrayingWithTheLulavInHand
