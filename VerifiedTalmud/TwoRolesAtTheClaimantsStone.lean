import VerifiedTalmud.Catalog
/-! 28b:4. The two descriptions of loss and finding each end with the same direction to the stone. Split at the repeated standing formula. Announcement precedes identification and retrieval by the other participant. -/
namespace Talmud.TwoRolesAtTheClaimantsStone
open Catalog

def words : List String := ["ת\"ר", "אבן", "טוען", "היתה", "בירושלים", "כל", "מי", "שאבדה", "לו", "אבידה", "נפנה", "לשם", "וכל", "מי", "שמוצא", "אבידה", "נפנה", "לשם", "זה", "עומד", "ומכריז", "וזה", "עומד", "ונותן", "סימנין", "ונוטלה", "וזו", "היא", "ששנינו", "צאו", "וראו", "אם", "נמחת", "אבן", "הטוען:"]

abbrev roles76 := words.splitOn "עומד"

theorem textualCase  :
    ((words.drop 5).take 13 = ["כל", "מי", "שאבדה", "לו", "אבידה", "נפנה", "לשם", "וכל", "מי", "שמוצא", "אבידה", "נפנה", "לשם"]) ∧
    (words.count "נפנה" = 2 ∧ words.count "לשם" = 2 ∧ words.idxOf "שאבדה" < words.idxOf "שמוצא") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 8 = ["זה", "עומד", "ומכריז", "וזה", "עומד", "ונותן", "סימנין", "ונוטלה"]) ∧
    (roles76.length = 3 ∧ roles76[1]! = ["ומכריז","וזה"] ∧ roles76[2]!.take 3 = ["ונותן","סימנין","ונוטלה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoRolesAtTheClaimantsStone
