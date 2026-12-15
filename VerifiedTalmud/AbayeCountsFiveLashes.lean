import VerifiedTalmud.Catalog
/-! 47b:6. Five: cooking the nerve on a Festival, eating the nerve, cooking meat in milk, eating meat in milk, and kindling; the inputs count each prohibition. Abaye; anyone the model marks as objecting is he. -/
namespace Talmud.AbayeCountsFiveLashes
open Catalog

def words : List String := ["איתיביה", "אביי", "המבשל", "גיד", "הנשה", "בחלב", "בי\"ט", "ואוכלו", "לוקה", "חמש", "לוקה", "משום", "מבשל", "גיד", "ביום", "טוב", "ולוקה", "משום", "אוכל", "גיד", "ולוקה", "משום", "מבשל", "בשר", "בחלב", "ולוקה", "משום", "אוכל", "בשר", "בחלב", "ולוקה", "משום", "הבערה", "ואי", "אמרינן", "הואיל", "אהבערה", "לא", "ליחייב", "הואיל", "דחזי", "ליה", "לצרכו"]

abbrev lashes (cookNerve eatNerve cookMeat eatMeat kindle : Nat) : Nat := cookNerve + eatNerve + cookMeat + eatMeat + kindle
abbrev objected (p : Person) : Bool := decide (p = «abaye»)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["איתיביה", "אביי"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 2 = ["לוקה", "חמש"]) ∧
    (lashes 1 1 1 1 1 = 5 ∧ lashes 1 1 1 1 k = 4 + k) := by
  refine ⟨by decide, ?_⟩
  unfold lashes
  omega

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 2 = ["איתיביה", "אביי"]) ∧
    (∀ p : Person, objected p = true → p = «abaye») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.AbayeCountsFiveLashes
