import VerifiedTalmud.Catalog
/-! 133b:10. The jaw is given only from an animal whose head the priest does not share; with one part of a hundred in the priest’s hand, the jaw is exempt. The priest has no share in the rest of the animal, so the other gifts remain due. This baraita refutes Ḥiyya bar Rav. -/
namespace Talmud.HeadMineAndTheRestYours
open Catalog

def words : List String := ["וליתני", "פטור", "מכולן", "ועוד", "תניא", "הראש", "שלי", "וכולה", "שלך", "אפי'", "אחד", "ממאה", "בראש", "פטור", "מן", "הלחי", "וחייב", "בכולן", "תיובתא", "דחייא", "בר", "רב", "תיובתא"]

abbrev giftDue (priestShare total : Nat) : Bool := decide (priestShare = 0) && decide (0 < total)

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-rav» then decide ((words.drop 19).take 3 = ["דחייא", "בר", "רב"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 10).take 6 = ["אחד", "ממאה", "בראש", "פטור", "מן", "הלחי"]) ∧
    (s = 1 → giftDue s 100 = false) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  decide

theorem consequence (s : Nat) :
    (inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 16).take 3 = ["וחייב", "בכולן", "תיובתא"]) ∧
    (s = 0 → giftDue s 100 = true) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  decide

end Talmud.HeadMineAndTheRestYours
