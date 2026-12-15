import VerifiedTalmud.Catalog
/-! 75a:7–8. The first flag marks relations with a woman and her daughter, the second a priest’s daughter who committed adultery; either is burned. Six descendants (his daughter, his daughter’s and son’s daughters, his wife’s daughter, her daughter’s and son’s daughters) and three ancestors (his mother-in-law, her mother and his father-in-law’s mother). -/
namespace Talmud.WomanAndHerDaughterByBurning
open Catalog

def paragraph7 : List String := ["מתני׳", "ואלו", "הן", "הנשרפין", "הבא", "על", "אשה", "ובתה", "ובת", "כהן", "שזנתה"]
def paragraph8 : List String := ["יש", "בכלל", "אשה", "ובתה", "בתו", "ובת", "בתו", "ובת", "בנו", "ובת", "אשתו", "ובת", "בתה", "ובת", "בנה", "חמותו", "ואם", "חמותו", "ואם", "חמיו:"]

def words : List String := paragraph7 ++ paragraph8
abbrev burned (wifeAndDaughter priestsDaughter : Bool) : Bool := wifeAndDaughter || priestsDaughter
abbrev included (descendants ancestors : Nat) : Nat := descendants + ancestors

theorem textualCase (p : Bool) :
    ((words.drop 4).take 7 = ["הבא", "על", "אשה", "ובתה", "ובת", "כהן", "שזנתה"]) ∧
    (burned true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    ((words.drop 11).take 4 = ["יש", "בכלל", "אשה", "ובתה"]) ∧
    (included 6 3 = 9) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomanAndHerDaughterByBurning
