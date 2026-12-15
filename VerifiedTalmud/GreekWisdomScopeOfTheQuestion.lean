import VerifiedTalmud.Catalog
/-! 82b:18–19. Test just the express censure of teaching a son Greek wisdom. A false result leaves the wider question open. The objection repeats Greek wisdom with a conjunction. Rabbi’s citation breaks off after the geographical qualifier. -/
namespace Talmud.GreekWisdomScopeOfTheQuestion
open Catalog

def paragraph18 : List String := ["באותה", "שעה", "אמרו", "ארור", "האיש", "שיגדל", "חזירים", "וארור", "האדם", "שילמד", "את", "בנו", "חכמת", "יוונית", "ועל", "אותה", "שעה", "שנינו", "מעשה", "שבא", "עומר", "מגנות", "הצריפין", "ושתי", "הלחם", "מבקעת", "עין", "סוכר:"]
def paragraph19 : List String := ["וחכמת", "יוונית", "מי", "אסירא", "והתניא", "אמר", "רבי", "בארץ", "ישראל"]

def words : List String := paragraph18 ++ paragraph19
abbrev censured (teachesSon wisdom : Bool) := teachesSon && wisdom
abbrev issue := paragraph19.take 2

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 34).take 1 = ["רבי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 7).take 7 = ["וארור", "האדם", "שילמד", "את", "בנו", "חכמת", "יוונית"]) ∧
    (censured t false = false ∧ (censured t true = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 28).take 4 = ["וחכמת", "יוונית", "מי", "אסירא"] ∧
     (words.drop 32).take 5 = ["והתניא", "אמר", "רבי", "בארץ", "ישראל"]) ∧
    (issue = ["וחכמת","יוונית"] ∧ (paragraph19.drop 7) = ["בארץ","ישראל"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GreekWisdomScopeOfTheQuestion
