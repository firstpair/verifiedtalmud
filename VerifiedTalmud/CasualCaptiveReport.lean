import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 27b:15–16. The flag marks a statement made in passing, without intent to testify. Count the two outings named in the story told before Rabbi. -/
namespace Talmud.CasualCaptiveReport
open Catalog

def paragraph15 : List String := ["אמר", "לך", "רב", "פפא", "כי", "תניא", "ההיא", "במסיחה", "לפי", "תומה"]
def paragraph16 : List String := ["כי", "הא", "דכי", "אתא", "רב", "דימי", "אמר", "רב", "חנן", "קרטיגנאה", "משתעי", "מעשה", "בא", "לפני", "רבי", "יהושע", "בן", "לוי", "ואמרי", "לה", "רבי", "יהושע", "בן", "לוי", "מישתעי", "מעשה", "בא", "לפני", "רבי", "באדם", "אחד", "שהיה", "מסיח", "לפי", "תומו", "ואמר", "אני", "ואמי", "נשבינו", "לבין", "העובדי", "כוכבים", "יצאתי", "לשאוב", "מים", "דעתי", "על", "אמי", "ללקט", "עצים", "דעתי", "על", "אמי", "והשיאה", "ר'", "לכהונה", "על", "פיו:"]

def words : List String := paragraph15 ++ paragraph16
abbrev accepted (casual : Bool) := casual

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «rav-dimi» then decide ((words.drop 15).take 1 = ["דימי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 25).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabi» then decide ((words.drop 23).take 2 = ["לפני", "רבי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hanan-of-carthage» then decide ((paragraph16.drop 7).take 3 = ["רב", "חנן", "קרטיגנאה"]) else
  false

theorem textualCase (c : Bool) :
    (participant «rav-hanan-of-carthage» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 7).take 3 = ["במסיחה", "לפי", "תומה"]) ∧
    (accepted c = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w g : Nat) :
    (participant «rav-hanan-of-carthage» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 52).take 11 = ["יצאתי", "לשאוב", "מים", "דעתי", "על", "אמי", "ללקט", "עצים", "דעתי", "על", "אמי"]) ∧
    (w = 1 → g = 1 → w + g = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CasualCaptiveReport
