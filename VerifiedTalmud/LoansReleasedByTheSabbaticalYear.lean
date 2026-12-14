import VerifiedTalmud.Catalog
/-! 37a:9. A note with a property lien, a note without one, and, all the more so, an oral loan. The first flag marks that a note without a lien is released; the second marks an oral loan. -/
namespace Talmud.LoansReleasedByTheSabbaticalYear
open Catalog

def words : List String := ["תנן", "התם", "השביעית", "משמטת", "את", "המלוה", "בין", "בשטר", "בין", "שלא", "בשטר", "רב", "ושמואל", "דאמרי", "תרוייהו", "בשטר", "שטר", "שיש", "בו", "אחריות", "נכסים", "שלא", "בשטר", "שאין", "בו", "אחריות", "נכסים", "כל", "שכן", "מלוה", "על", "פה"]

abbrev releasedKinds (withLien withoutLien oral : Nat) : Nat := withLien + withoutLien + oral
abbrev oralReleased (unsecuredNoteReleased isOral : Bool) := unsecuredNoteReleased && isOral

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 11).take 3 = ["רב", "ושמואל", "דאמרי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 3 = ["ושמואל", "דאמרי", "תרוייהו"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 9 = ["השביעית", "משמטת", "את", "המלוה", "בין", "בשטר", "בין", "שלא", "בשטר"]) ∧
    (a = 1 → b = 1 → c = 1 → releasedKinds a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold releasedKinds
  omega

theorem consequence (o : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 5 = ["כל", "שכן", "מלוה", "על", "פה"]) ∧
    (oralReleased true o = o ∧ oralReleased false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.LoansReleasedByTheSabbaticalYear
