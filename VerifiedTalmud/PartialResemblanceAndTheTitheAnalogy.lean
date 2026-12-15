import VerifiedTalmud.Catalog
/-! 12a:17–19. Restrict to offspring resembling another species. The rejected analogy counts partial maternal marks and the selected analogy excludes the case. Leave redemption independent after the baraita is explained as a tithe ruling. -/
namespace Talmud.PartialResemblanceAndTheTitheAnalogy
open Catalog

def paragraph17 : List String := ["אלא", "למעשר", "תחת", "תחת", "מקדשים", "גמר", "אלא", "לפטר", "חמור"]
def paragraph18 : List String := ["לא", "לעולם", "למעשר", "וכגון", "שיש", "בו", "מקצת", "סימנין", "מהו", "דתימא", "העברה", "העברה", "מבכור", "גמר"]
def paragraph19 : List String := ["קמ\"ל", "תחת", "תחת", "מקדשים", "גמר"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev titheBy (partialMarks useFirstborn : Bool) := partialMarks && useFirstborn
abbrev readings (redeems : Bool) := (titheBy true false, redeems)

theorem textualCase (m : Bool) :
    ((words.drop 13).take 10 = ["שיש", "בו", "מקצת", "סימנין", "מהו", "דתימא", "העברה", "העברה", "מבכור", "גמר"] ∧
     (words.drop 23).take 5 = ["קמ\"ל", "תחת", "תחת", "מקדשים", "גמר"]) ∧
    (titheBy m true ≠ titheBy m false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r : Bool) :
    ((words.drop 6).take 3 = ["אלא", "לפטר", "חמור"] ∧
     (words.drop 9).take 3 = ["לא", "לעולם", "למעשר"]) ∧
    ((readings r).1 = false ∧ (readings r).2 ≠ (readings (!r)).2) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PartialResemblanceAndTheTitheAnalogy
