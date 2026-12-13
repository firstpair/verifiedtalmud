import VerifiedTalmud.Catalog
/-! 24a:7. Using whole cubits, first opening more than ten and then leaving ten is equivalent to restoring a positive excess over ten. Once the enlarged gap is given, the stated final width fixes the restored width uniquely. -/
namespace Talmud.NahmanAndShmuelMeasureTheBreach
open Catalog

def words : List String := ["אמר", "רב", "נחמן", "אמר", "שמואל", "קרפף", "יותר", "מבית", "סאתים", "שלא", "הוקף", "לדירה", "כיצד", "הוא", "עושה", "פורץ", "בו", "פירצה", "יותר", "מעשר", "וגודרו", "ומעמידו", "על", "עשר", "ומותר"]

def process (gap restored : Nat) := 10 < gap ∧ gap - restored = 10

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase (g r : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 5 = ["פורץ", "בו", "פירצה", "יותר", "מעשר"] ∧
     (words.drop 20).take 4 = ["וגודרו", "ומעמידו", "על", "עשר"]) ∧
    (process g r ↔ 0 < r ∧ g = 10 + r) := by
  refine ⟨by decide, ?_⟩
  unfold process
  omega

theorem consequence (g r s : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 12).take 3 = ["כיצד", "הוא", "עושה"] ∧
     (words.drop 21).take 4 = ["ומעמידו", "על", "עשר", "ומותר"]) ∧
    (process g r → process g s → r = s) := by
  refine ⟨by decide, ?_⟩
  unfold process
  omega

end Talmud.NahmanAndShmuelMeasureTheBreach
