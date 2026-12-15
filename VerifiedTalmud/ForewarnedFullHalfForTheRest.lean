import VerifiedTalmud.Catalog
/-! 37a:21–22. Where the ox is forewarned for that victim the owner pays full damage, and otherwise half. Rav Yannai (some texts read Rabbi Yannai) is identified with the catalog entry rabbi-yannai, which lists רב ינאי as an alias. d is the damage, taken as even. On that reading the first clause explains the case it states. The first flag is the reading “but is not forewarned”; the second that the first clause is in view. -/
namespace Talmud.ForewarnedFullHalfForTheRest
open Catalog

def paragraph21 : List String := ["אמר", "רב", "ינאי", "מרישא", "נמי", "דיקא", "דקתני", "את", "שמועד", "לו", "משלם", "נזק", "שלם", "ואת", "שאינו", "מועד", "לו", "[משלם]", "ח\"נ"]
def paragraph22 : List String := ["אי", "אמרת", "בשלמא", "ואינו", "מועד", "קתני", "פרושי", "קא", "מפרש", "לה"]

def words : List String := paragraph21 ++ paragraph22
abbrev fullDamage (d : Nat) : Nat := d
abbrev halfDamage (d : Nat) : Nat := d / 2
abbrev explainsClause (butNotForewarned firstClause : Bool) : Bool := butNotForewarned && firstClause

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 1).take 2 = ["רב", "ינאי"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 7).take 6 = ["את", "שמועד", "לו", "משלם", "נזק", "שלם"]) ∧
    (halfDamage (2 * d) = d ∧ fullDamage (2 * d) = 2 * halfDamage (2 * d)) := by
  refine ⟨by decide, ?_⟩
  unfold fullDamage halfDamage
  omega

theorem consequence (f : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 22).take 7 = ["ואינו", "מועד", "קתני", "פרושי", "קא", "מפרש", "לה"]) ∧
    (explainsClause true true = true ∧ explainsClause false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ForewarnedFullHalfForTheRest
