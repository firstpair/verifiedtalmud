import VerifiedTalmud.Catalog
/-! 52b:17. In the latter-clause reading a Jewish actor cannot revoke the gentile interest even in the partnership case. The comparison considers only the two actors and the gentile interest. The continuation on 53a completes the name as Rabbi Hillel son of Rabbi Volas. The gentile can revoke his own interest. No inference is made here about the remaining share. -/
namespace Talmud.HillelOnTheLatterClauseOfRevocation
open Catalog

def words : List String := ["איכא", "דמתני", "לה", "אסיפא", "ישראל", "אינו", "מבטל", "עבודת", "כוכבים", "של", "עובד", "כוכבים", "פשיטא", "א\"ר", "הילל", "בריה"]

abbrev revoke472 (gentileActor ownShare : Bool) := gentileActor && ownShare

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hillel-b-rabbi-valles» then decide ((words.drop 14).take 1 = ["הילל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-hillel-b-rabbi-valles» = true ∧
     (words.drop 4).take 8 = ["ישראל", "אינו", "מבטל", "עבודת", "כוכבים", "של", "עובד", "כוכבים"]) ∧
    (revoke472 false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-hillel-b-rabbi-valles» = true ∧
     (words.drop 12).take 4 = ["פשיטא", "א\"ר", "הילל", "בריה"]) ∧
    (revoke472 true true = true ∧ revoke472 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HillelOnTheLatterClauseOfRevocation
