import VerifiedTalmud.Catalog
/-! 68b:9. Compare the verb describing the thread with the final verb in Rabbi Ishmael’s citation from Isaiah. Account for the final nun in the singular and the medial nun before the plural ending. Compare the lengths and the plural ending directly in the text. -/
namespace Talmud.IshmaelScarletSignal
open Catalog

def words : List String := ["ר'", "ישמעאל", "אומר", "והלא", "סימן", "אחר", "היה", "להם", "לשון", "של", "זהורית", "היה", "קשור", "על", "פתחו", "של", "היכל", "וכשהגיע", "שעיר", "למדבר", "היה", "הלשון", "מלבין", "שנאמר", "(ישעיהו", "א,", "יח)", "אם", "יהיו", "חטאיכם", "כשנים", "כשלג", "ילבינו"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def reported := letters (words.getD 22 "")
def cited := letters (words.getD 32 "")

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 1 = ["ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 20).take 3 = ["היה", "הלשון", "מלבין"] ∧
     (words.drop 31).take 2 = ["כשלג", "ילבינו"]) ∧
    ((reported.drop 1).take 3 = (cited.drop 1).take 3 ∧ reported.drop 4 = letters "ן" ∧ cited.drop 4 = letters "נו") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 27).take 6 = ["אם", "יהיו", "חטאיכם", "כשנים", "כשלג", "ילבינו"]) ∧
    (reported.length + 1 = cited.length ∧ cited.getLast? = some 'ו') := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IshmaelScarletSignal
