import VerifiedTalmud.Catalog
/-! 36b:13. Courts are 0 the Hasmonean, 1 David’s; acts are 0 intercourse, 1 seclusion. The Hasmonean court decreed only against intercourse, not seclusion. Seclusion was already decreed by the court of King David. -/
namespace Talmud.HasmoneanAndDavidicDecrees
open Catalog

def words : List String := ["כי", "גזרו", "בית", "דינו", "של", "חשמונאי", "ביאה", "אבל", "ייחוד", "לא", "ואתו", "אינהו", "גזור", "אפי'", "ייחוד", "ייחוד", "נמי", "בית", "דינו", "של", "דוד", "גזרו"]

abbrev decreedBy (court act : Nat) : Bool := (court == 0 && act == 0) || (court == 1 && act ≤ 1)

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 19).take 2 = ["של", "דוד"]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     (words.drop 0).take 10 = ["כי", "גזרו", "בית", "דינו", "של", "חשמונאי", "ביאה", "אבל", "ייחוד", "לא"]) ∧
    (decreedBy 0 0 = true ∧ decreedBy 0 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     (words.drop 15).take 7 = ["ייחוד", "נמי", "בית", "דינו", "של", "דוד", "גזרו"]) ∧
    (decreedBy 1 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HasmoneanAndDavidicDecrees
