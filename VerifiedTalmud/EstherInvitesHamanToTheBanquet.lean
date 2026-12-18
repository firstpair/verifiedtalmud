import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 15b:12. Esther asks that the king and Haman come to the banquet; the invitation stands only with both. The first flag is the king; the second Haman. She hid traps for him, as it is said: Let their table before them become a snare. The first flag is that Haman was invited; the second that a table was set before him. -/
namespace Talmud.EstherInvitesHamanToTheBanquet
open Catalog

def words : List String := ["יבא", "המלך", "והמן", "אל", "המשתה", "ת\"ר", "מה", "ראתה", "אסתר", "שזימנה", "את", "המן", "ר\"א", "אומר", "פחים", "טמנה", "לו", "שנאמר", "(תהלים", "סט,", "כג)", "יהי", "שלחנם", "לפניהם", "לפח"]

abbrev invites (king haman : Bool) : Bool := king && haman
abbrev trapSet (invited table : Bool) : Bool := invited && table

def inPassage (p : Person) : Bool :=
  if p = «esther» then decide ((words.drop 8).take 1 = ["אסתר"]) else
  if p = «haman» then decide ((words.drop 11).take 1 = ["המן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-esther-invitation» then decide ((words.drop 12).take 1 = ["ר\"א"]) else
  if p = «ahasuerus» then decide ((words.drop 1).take 1 = ["המלך"]) else
  false

theorem textualCase (k : Bool) :
    (participant «rabbi-elazar-esther-invitation» = true ∧
     participant «ahasuerus» = true) ∧
    ((inPassage «esther» = true ∧
     inPassage «haman» = true ∧
     (words.drop 0).take 5 = ["יבא", "המלך", "והמן", "אל", "המשתה"]) ∧
    (invites k true = k ∧ invites true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (t : Bool) :
    (participant «rabbi-elazar-esther-invitation» = true ∧
     participant «ahasuerus» = true) ∧
    ((inPassage «esther» = true ∧
     inPassage «haman» = true ∧
     (words.drop 21).take 4 = ["יהי", "שלחנם", "לפניהם", "לפח"]) ∧
    (trapSet true t = t ∧ trapSet false t = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.EstherInvitesHamanToTheBanquet
