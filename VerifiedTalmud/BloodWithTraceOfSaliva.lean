import VerifiedTalmud.Catalog
/-! 105a:19–21. The ruling sent to Shmuel’s father assumes a trace of saliva. The resolution limits this to blood she sucks in, not blood that flows by itself. The first flag marks his discharge and the second blood that comes from the mouth. The baraita declares such blood pure. -/
namespace Talmud.BloodWithTraceOfSaliva
open Catalog

def paragraph19 : List String := ["שלחו", "ליה", "לאבוה", "דשמואל", "יבמה", "שרקקה", "דם", "תחלוץ", "לפי", "שאי", "אפשר", "לדם", "בלא", "צחצוח", "רוק"]
def paragraph20 : List String := ["מיתיבי", "יכול", "יהא", "דם", "היוצא", "מפיו", "ומפי", "האמה", "טמא", "ת\"ל", "(ויקרא", "טו,", "ב)", "זובו", "טמא", "ואין", "דם", "היוצא", "מפיו", "ומפי", "האמה", "טמא", "אלא", "טהור"]
def paragraph21 : List String := ["ל\"ק", "כאן", "במוצצת", "כאן", "בשותת:"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev salivaIn (sucked flowing : Bool) := sucked && !flowing
abbrev impure (zavDischarge fromMouth : Bool) := zavDischarge && !fromMouth

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 2).take 2 = ["לאבוה", "דשמואל"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 8).take 7 = ["לפי", "שאי", "אפשר", "לדם", "בלא", "צחצוח", "רוק"] ∧
     (words.drop 40).take 4 = ["כאן", "במוצצת", "כאן", "בשותת:"]) ∧
    (salivaIn s f = true ↔ s = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (z m : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 30).take 9 = ["ואין", "דם", "היוצא", "מפיו", "ומפי", "האמה", "טמא", "אלא", "טהור"]) ∧
    (impure z m = true ↔ z = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases z <;> cases m <;> decide

end Talmud.BloodWithTraceOfSaliva
