import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 95b:4, 95b:5, 95b:13, 95b:14. Assume a pour gives absorption without cooking. Both readings include that case, as in the proof proposed by Rava. Hold the pouring case fixed and vary whether cooking alone suffices. The difference occurs precisely with heat and no absorption, as when meat hangs in the oven. Following the refutation concerning bar Ahilai, compare the metal exception reported by Rav Ashi for Rav’s ruling with the alternative based on heating direction. Here internal heat suffices for clay. Assume fear of breakage prevents changing the ordinary heating to internal heating. Restrict the conclusion to clay under this practical assumption. -/
namespace Talmud.SuspendedMeatAndTheEarthenOven
open Catalog

def paragraph4 : List String := ["גמ׳", "ת\"ר", "(ויקרא", "ו,", "כא)", "אשר", "תבושל", "בו", "אין", "לי", "אלא", "שבישל", "בו", "עירה", "לתוכו", "רותח", "מנין", "ת\"ל", "ואשר", "תבושל", "בו", "ישבר"]
def paragraph5 : List String := ["בעי", "רמי", "בר", "חמא", "תלאו", "באויר", "תנור", "מהו", "אבישול", "ובילוע", "הוא", "דקפיד", "רחמנא", "או", "דילמא", "אבישול", "בלא", "בילוע"]
def paragraph13 : List String := ["ואי", "בעית", "אימא", "בתנור", "של", "חרס", "זה", "הסיקו", "מבפנים", "וזה", "הסיקו", "מבחוץ"]
def paragraph14 : List String := ["ונעביד", "הסקה", "מבפנים", "חייס", "עלייהו", "דמתברי", "הילכך", "האי", "כוביא", "הסיקו", "מבחוץ", "הוא", "ואסיר"]
def context95bp6 : List String := ["אמר", "רבא", "ת\"ש", "אחד", "שבישל", "בו", "ואחד", "שעירה", "לתוכו", "רותח"]
def context95bp7 : List String := ["בלוע", "בלא", "בישול", "לא", "קמיבעיא", "לן", "כי", "קמיבעיא", "לן", "בישול", "בלא", "בילוע", "מאי"]
def context95bp12 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "וכי", "מאחר", "דאיתותב", "רבה", "בר", "אהיליי", "אמאי", "אמר", "רב", "קדירות", "בפסח", "ישברו", "אמר", "ליה", "רב", "מוקי", "לה", "ההיא", "בשל", "מתכת"]
def words : List String := paragraph4 ++ paragraph5 ++ paragraph13 ++ paragraph14

def liable (heatAlone cooks absorbs : Bool) := absorbs || (cooks && heatAlone)
def canPurge (metal heatedInside : Bool) := metal || heatedInside
def appliedHeat (ordinaryInternal fragile : Bool) := ordinaryInternal || !fragile

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 23).take 3 = ["רמי", "בר", "חמא"]) else
  if p = «rava» then decide ((context95bp6.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «ravina-(i)» then decide ((context95bp12.drop 2).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((context95bp12.drop 3).take 2 = ["לרב", "אשי"]) else
  if p = «rava-b-ahilai» then decide ((context95bp12.drop 8).take 3 = ["רבה", "בר", "אהיליי"]) else
  if p = «rav» then decide ((context95bp12.drop 12).take 2 = ["אמר", "רב"]) else
  false

theorem pouredIn (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 4 = ["עירה", "לתוכו", "רותח", "מנין"]) ∧
    (liable h false true = true ∧ liable h false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem ovenAir (c a : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rava» = true ∧
     (context95bp7.drop 9).take 4 = ["בישול", "בלא", "בילוע", "מאי"] ∧
     (words.drop 26).take 4 = ["תלאו", "באויר", "תנור", "מהו"] ∧
     (words.drop 35).take 5 = ["או", "דילמא", "אבישול", "בלא", "בילוע"]) ∧
    (liable true c a ≠ liable false c a ↔ c = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem twoReplies (m : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava-b-ahilai» = true ∧
     inPassage «rav» = true ∧
     (words.drop 43).take 9 = ["בתנור", "של", "חרס", "זה", "הסיקו", "מבפנים", "וזה", "הסיקו", "מבחוץ"]) ∧
    (canPurge m true ≠ canPurge m false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem riskOfBreaking (i f : Bool) :
    ((words.drop 55).take 10 = ["חייס", "עלייהו", "דמתברי", "הילכך", "האי", "כוביא", "הסיקו", "מבחוץ", "הוא", "ואסיר"]) ∧
    (canPurge false (appliedHeat i f) = false ↔ i = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases f <;> decide

end Talmud.SuspendedMeatAndTheEarthenOven
