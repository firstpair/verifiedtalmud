import VerifiedTalmud.Catalog
/-! 14b:6, 14b:16–17, 14b:18–19. The discussion includes Rav Ashi’s reading. In the orphans case Rava cites Rav Naḥman for prior seizure during life. This allows collection from movables under that assumption. Isolate the first proposal as a test on whether assets had already been sold. This reading is challenged in the next line. The replacement tests the tribunal’s qualification for the relevant penalty proceedings. With no other conditions varied, it can allow earlier sale or reject unsold property on that separate ground. -/
namespace Talmud.AssetsAndTheCompetentCourt
open Catalog

def paragraph6 : List String := ["שוה", "כסף"]
def paragraph16 : List String := ["בפני", "בית", "דין:"]
def paragraph17 : List String := ["פרט", "למוכר", "נכסיו", "ואחר", "כך", "הולך", "לבית", "דין"]
def paragraph18 : List String := ["שמע", "מינה", "לוה", "ומכר", "נכסיו", "ואחר", "כך", "בא", "לבית", "דין", "אין", "בית", "דין", "גובין", "לו", "מהן"]
def paragraph19 : List String := ["אלא", "פרט", "לב\"ד", "הדיוטות:"]
def context14bp11 : List String := ["אלא", "אמר", "רב", "אשי", "שוה", "כסף", "ולא", "כסף", "והני", "כולהו", "כסף", "נינהו"]
def context14bp15 : List String := ["כדאמר", "רבא", "אמר", "רב", "נחמן", "שתפס", "מחיים", "הכא", "נמי", "שתפס", "מחיים:"]
def context14bp7 : List String := ["דתנו", "רבנן", "שוה", "כסף", "מלמד", "שאין", "בית", "דין", "נזקקין", "אלא", "לנכסים", "שיש", "להן", "אחריות", "אבל", "אם", "קדם", "ניזק", "ותפס", "מטלטלין", "בית", "דין", "גובין", "לו", "מהן"]
def words : List String := paragraph6 ++ paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19

def proceeds (land seizedInLife : Bool) := land || seizedInLife
def initialReading (soldBefore : Bool) := !soldBefore
def qualified (ordained requiresExperts : Bool) := ordained || !requiresExperts

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context14bp11.drop 1).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rava» then decide ((context14bp15.drop 0).take 2 = ["כדאמר", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context14bp15.drop 2).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem movables (realEstate : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context14bp7.drop 15).take 5 = ["אם", "קדם", "ניזק", "ותפס", "מטלטלין"] ∧
     (words.drop 0).take 2 = ["שוה", "כסף"]) ∧
    ((proceeds realEstate true ≠ proceeds realEstate false ↔ realEstate = false)) := by
  refine ⟨by decide, ?_⟩
  cases realEstate <;> decide

theorem suggestion (earlier : Bool) :
    ((words.drop 2).take 3 = ["בפני", "בית", "דין:"] ∧
     (words.drop 5).take 8 = ["פרט", "למוכר", "נכסיו", "ואחר", "כך", "הולך", "לבית", "דין"]) ∧
    ((initialReading earlier = false ↔ earlier = true)) := by
  refine ⟨by decide, ?_⟩
  cases earlier <;> decide

theorem replacement (judge sold : Bool) :
    ((words.drop 13).take 5 = ["שמע", "מינה", "לוה", "ומכר", "נכסיו"] ∧
     (words.drop 29).take 4 = ["אלא", "פרט", "לב\"ד", "הדיוטות:"]) ∧
    ((qualified judge true ≠ initialReading sold ↔ judge = sold) ∧ qualified false true ≠ qualified false false) := by
  refine ⟨by decide, ?_⟩
  cases judge <;> cases sold <;> decide

end Talmud.AssetsAndTheCompetentCourt
