import VerifiedTalmud.Catalog
/-! 100a:1–2. Let a and b be the distances of two people from the side road, as in Rav Ashi’s explanation. The flags record that the choosers are the public and that they selected the path. -/
namespace Talmud.CrookedSideRoad
open Catalog

def paragraph1 : List String := ["רב", "אשי", "אמר", "כל", "מן", "הצד", "דרך", "עקלתון", "היא", "קרובה", "לזה", "ורחוקה", "לזה"]
def paragraph2 : List String := ["ולימא", "להו", "שקלו", "דידכו", "והבו", "לי", "דידי", "הא", "מני", "רבי", "אליעזר", "היא", "דתניא", "ר'", "יהודה", "אומר", "משום", "רבי", "אליעזר", "רבים", "שבררו", "דרך", "לעצמם", "מה", "שבררו", "בררו"]

def words : List String := paragraph1 ++ paragraph2
abbrev stands (ofPublic chose : Bool) := ofPublic && chose

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 1 = ["אשי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 27).take 3 = ["יהודה", "אומר", "משום"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 23).take 1 = ["אליעזר"]) else
  false

theorem textualCase (a b t : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 4 = ["קרובה", "לזה", "ורחוקה", "לזה"]) ∧
    (a + b = t → a < b → 2 * a < t) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 32).take 7 = ["רבים", "שבררו", "דרך", "לעצמם", "מה", "שבררו", "בררו"]) ∧
    (stands p c = true ↔ p = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.CrookedSideRoad
