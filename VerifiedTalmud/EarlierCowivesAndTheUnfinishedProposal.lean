import VerifiedTalmud.Catalog
/-! 15a:1–3. Record halitza and levirate marriage separately. Treat the proposal as unadopted. Assume earlier marriages if the school acted. Test only the suggested retrospective difficulty. -/
namespace Talmud.EarlierCowivesAndTheUnfinishedProposal
open Catalog

def paragraph1 : List String := ["שיהו", "חולצות", "ולא", "מתייבמות", "לא", "הספיקו", "לגמור", "את", "הדבר", "עד", "שנטרפה", "השעה"]
def paragraph2 : List String := ["א\"ל", "רשב\"ג", "מה", "נעשה", "להם", "לצרות", "הראשונות", "מעתה"]
def paragraph3 : List String := ["אי", "אמרת", "בשלמא", "עשו", "היינו", "דקאמר", "מה", "נעשה", "אלא", "אי", "אמרת", "לא", "עשו", "מאי", "מה", "נעשה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev proposal (release marriage : Bool) := release && !marriage
abbrev earlierConflict (acted appliesBack : Bool) := acted && appliesBack && !(proposal false true)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 13).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (h m : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 4 = ["שיהו", "חולצות", "ולא", "מתייבמות"] ∧
     (words.drop 4).take 5 = ["לא", "הספיקו", "לגמור", "את", "הדבר"]) ∧
    (proposal h m = true ↔ h = true ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

theorem consequence (a r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 6 = ["מה", "נעשה", "להם", "לצרות", "הראשונות", "מעתה"] ∧
     (words.drop 28).take 8 = ["אלא", "אי", "אמרת", "לא", "עשו", "מאי", "מה", "נעשה"]) ∧
    (earlierConflict a r = true ↔ a = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

end Talmud.EarlierCowivesAndTheUnfinishedProposal
