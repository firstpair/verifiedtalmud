import VerifiedTalmud.Catalog
import VerifiedTalmud.TwoPartnersInAnnulment
import VerifiedTalmud.SeveringOrWeakeningTwoOlives
/-! 71b:1. Use the severing and weakening models from the olive example to represent Rabbi Natan’s distinction. A full surviving component is available for transfer only on the severing account. In the stated succession, compare the father’s completion of an intact share with Beit Hillel’s requirement of a new joint act. Assume both persons are otherwise eligible. -/
namespace Talmud.AWholeVowAndTwoShares
open Catalog

def words : List String := ["בית", "שמאי", "סברי", "נדרים", "נמי", "שראוי", "לארוס", "נתרוקנה", "רשות", "לאב", "ומיגז", "גייז", "בית", "הלל", "סברי", "אביה", "ובעלה", "אחרון", "מפירין", "נדריה", "ולא", "מיגז", "גייז"]
def context71ap5 : List String := ["א\"ר", "נתן", "הן", "הן", "דברי", "בית", "שמאי", "אבל", "בית", "הלל", "אומרים", "אין", "יכול", "להפר", "במאי", "פליגי"]
def context71ap4 : List String := ["תניא", "כוותיה", "דשמואל", "נערה", "המאורסה", "אביה", "ובעלה", "מפירין", "נדריה", "כיצד", "שמע", "אביה", "והפר", "לה", "ולא", "הספיק", "הבעל", "לשמוע", "עד", "שמת", "ונתארסה", "בו", "ביום", "ואפי'", "מאה", "פעמים", "אביה", "ובעלה", "האחרון", "מפירין", "נדריה", "שמע", "בעלה", "והפר", "לה", "ולא", "הספיק", "האב", "לשמוע", "עד", "שמת", "הבעל", "חוזר", "האב", "ומפר", "חלקו", "של", "בעל"]


open TwoPartnersInAnnulment SeveringOrWeakeningTwoOlives
def survivesAsWhole (severs : Bool) : Bool := decide (fullUnit (residual severs))
def completes (severs father lastMan : Bool) :=
  if survivesAsWhole severs then father else joint father lastMan true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((context71ap5.drop 0).take 2 = ["א\"ר", "נתן"]) else
  false

theorem separable (s : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (context71ap4.drop 42).take 6 = ["חוזר", "האב", "ומפר", "חלקו", "של", "בעל"] ∧
     (words.drop 0).take 12 = ["בית", "שמאי", "סברי", "נדרים", "נמי", "שראוי", "לארוס", "נתרוקנה", "רשות", "לאב", "ומיגז", "גייז"]) ∧
    (survivesAsWhole s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem replacement (f b : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 12).take 11 = ["בית", "הלל", "סברי", "אביה", "ובעלה", "אחרון", "מפירין", "נדריה", "ולא", "מיגז", "גייז"]) ∧
    (completes true f b ≠ completes false f b ↔ f = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

end Talmud.AWholeVowAndTwoShares
