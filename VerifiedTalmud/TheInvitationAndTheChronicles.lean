import VerifiedTalmud.Catalog
/-! 19a:18. Resolve the final pronoun to the king in the reading that begins on that night. Model only the two guests mentioned in the explanation of the request. -/
namespace Talmud.TheInvitationAndTheChronicles
open Catalog

def words : List String := ["ומ\"ד", "מבלילה", "ההוא", "מה", "ראה", "אחשורוש", "להביא", "את", "ספר", "הזכרונות", "על", "ככה", "דזמינתיה", "אסתר", "להמן", "בהדיה", "ומה", "הגיע", "אליהם", "דאתרחיש", "ניסא"]

abbrev host := «esther»
abbrev guests := [«haman», «ahasuerus»]
abbrev requester := «ahasuerus»

def inPassage (p : Person) : Bool :=
  if p = «ahasuerus» then decide ((words.drop 5).take 1 = ["אחשורוש"]) else
  if p = «esther» then decide ((words.drop 13).take 1 = ["אסתר"]) else
  if p = «haman» then decide ((words.drop 14).take 1 = ["להמן"]) else
  false

theorem textualCase  :
    (inPassage «ahasuerus» = true ∧
     inPassage «esther» = true ∧
     inPassage «haman» = true ∧
     (words.drop 3).take 7 = ["מה", "ראה", "אחשורוש", "להביא", "את", "ספר", "הזכרונות"] ∧
     (words.drop 12).take 4 = ["דזמינתיה", "אסתר", "להמן", "בהדיה"]) ∧
    (requester ∈ guests ∧ requester ≠ host ∧ host ∉ guests) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ahasuerus» = true ∧
     inPassage «esther» = true ∧
     inPassage «haman» = true ∧
     (words.drop 12).take 4 = ["דזמינתיה", "אסתר", "להמן", "בהדיה"] ∧
     (words.drop 16).take 5 = ["ומה", "הגיע", "אליהם", "דאתרחיש", "ניסא"]) ∧
    (guests.erase requester = [«haman»] ∧ guests.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheInvitationAndTheChronicles
