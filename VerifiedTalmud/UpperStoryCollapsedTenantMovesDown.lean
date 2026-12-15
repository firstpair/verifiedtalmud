import VerifiedTalmud.Catalog
/-! 116b:13–14. The flags mark that the rented upper story collapsed and that the owner repairs it. If the owner refuses to repair, the tenant goes down and lives below until it is repaired. Part 0 is the ceiling, part 1 the plaster floor above it; the first input marks the owner of the lower story. Rabbi Yosei, the Tanna of the Mishnah, assigns the ceiling to the lower owner and the plaster to the upper. -/
namespace Talmud.UpperStoryCollapsedTenantMovesDown
open Catalog

def paragraph13 : List String := ["מתני׳", "הבית", "והעלייה", "נפחתה", "העלייה", "ואין", "בעל", "הבית", "רוצה", "לתקן", "הרי", "בעל", "העלייה", "יורד", "ודר", "למטה", "עד", "שיתקן", "לו", "את", "העלייה"]
def paragraph14 : List String := ["ר'", "יוסי", "אומר", "התחתון", "נותן", "את", "התקרה", "והעליון", "את", "המעזיבה:"]

def words : List String := paragraph13 ++ paragraph14
abbrev tenantLivesBelow (collapsed ownerRepairs : Bool) : Bool := collapsed && !ownerRepairs
abbrev provides (lowerOwner : Bool) (part : Nat) : Bool := if part == 0 then lowerOwner else !lowerOwner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 22).take 1 = ["יוסי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 6 = ["הרי", "בעל", "העלייה", "יורד", "ודר", "למטה"]) ∧
    (tenantLivesBelow true false = true ∧ tenantLivesBelow c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 24).take 6 = ["התחתון", "נותן", "את", "התקרה", "והעליון", "את"]) ∧
    (provides true 0 = true ∧ provides false 1 = true ∧ provides true 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UpperStoryCollapsedTenantMovesDown
