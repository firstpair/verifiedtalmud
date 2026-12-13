import VerifiedTalmud.Catalog
/-! 19a:2–3. Restrict to offspring. Direct means offering the animal itself in the stated exception instead of using sale proceeds. Compare Rabbi Eliezer with the anonymous rule in this citation. After Passover both descriptions concern peace offerings. Vary only the position on using the animal itself. -/
namespace Talmud.EliezerOffspringRoutes
open Catalog

def paragraph2 : List String := ["איתיביה", "אביי", "וכי", "בעי", "רבי", "אליעזר", "שם", "עולה", "על", "אמו", "והא", "תניא", "המפריש", "נקבה", "לפסחו", "ירעה", "עד", "שיסתאב", "ותמכר", "ויביא", "בדמיה", "פסח", "ילדה", "ירעה", "עד", "שיסתאב", "וימכר", "ויביא", "בדמיו", "פסח"]
def paragraph3 : List String := ["נשתיירה", "אחר", "הפסח", "תרעה", "עד", "שיסתאב", "ויביא", "בדמיה", "שלמים", "ילדה", "ירעה", "עד", "שיסתאב", "וימכר", "ויביא", "בדמיו", "שלמים", "ר\"א", "אומר", "הוא", "עצמו", "יקרב", "בשלמים"]

def words : List String := paragraph2 ++ paragraph3
abbrev direct (afterFestival special : Bool) := afterFestival = true ∧ special = true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 1 = ["אליעזר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 22).take 8 = ["ילדה", "ירעה", "עד", "שיסתאב", "וימכר", "ויביא", "בדמיו", "פסח"] ∧
     (words.drop 47).take 6 = ["ר\"א", "אומר", "הוא", "עצמו", "יקרב", "בשלמים"]) ∧
    ((direct t true ∧ ¬ direct t false) ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 30).take 3 = ["נשתיירה", "אחר", "הפסח"] ∧
     (words.drop 44).take 3 = ["ויביא", "בדמיו", "שלמים"] ∧
     (words.drop 49).take 4 = ["הוא", "עצמו", "יקרב", "בשלמים"]) ∧
    ((direct true a ↔ direct true b) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EliezerOffspringRoutes
