import VerifiedTalmud.Catalog
/-! 33b:18–19. The second flag marks a wife who keeps the laws of menstruation as the Sages teach, so that her husband is not impure through her. The flags mark the Sadducee wives’ fear of the Pharisees and their showing blood to the Sages. -/
namespace Talmud.SadduceeWivesShowTheSages
open Catalog

def paragraph18 : List String := ["תנו", "רבנן", "מעשה", "בצדוקי", "אחד", "שספר", "עם", "כהן", "גדול", "בשוק", "ונתזה", "צנורא", "מפיו", "ונפלה", "לכהן", "גדול", "על", "בגדיו", "והוריקו", "פניו", "של", "כהן", "גדול", "וקדם", "אצל", "אשתו"]
def paragraph19 : List String := ["אמרה", "לו", "אף", "על", "פי", "שנשי", "צדוקים", "הן", "מתיראות", "מן", "הפרושים", "ומראות", "דם", "לחכמים"]

def words : List String := paragraph18 ++ paragraph19
abbrev garmentsImpure (salivaFell wifeObservant : Bool) := salivaFell && !wifeObservant
abbrev wivesReliable (fearPharisees showBloodToSages : Bool) := fearPharisees && showBloodToSages

theorem textualCase (w : Bool) :
    ((words.drop 10).take 8 = ["ונתזה", "צנורא", "מפיו", "ונפלה", "לכהן", "גדול", "על", "בגדיו"]) ∧
    (garmentsImpure true w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f s : Bool) :
    ((words.drop 34).take 6 = ["מתיראות", "מן", "הפרושים", "ומראות", "דם", "לחכמים"]) ∧
    (wivesReliable f s = true ↔ f = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.SadduceeWivesShowTheSages
