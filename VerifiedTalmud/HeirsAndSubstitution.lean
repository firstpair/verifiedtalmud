import VerifiedTalmud.Catalog
/-! 6a:5–6. One heir can, but two together cannot. Rav Asi is not named because the catalog divides that name between two entries. The consecrator adds a fifth when he redeems it; the flags mark the consecrator and redemption. -/
namespace Talmud.HeirsAndSubstitution
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "רב", "אסי", "לרב", "אשי", "ומינה", "אי", "אמרת", "בשלמא", "קניא", "להו", "היינו", "דחד", "מיהא", "מימר", "אלא", "אי", "אמרת", "לא", "קניא", "להו", "היכי", "מימר"]
def paragraph6 : List String := ["והאמר", "רבי", "אבהו", "אמר", "ר'", "יוחנן", "המקדיש", "מוסיף", "חומש", "ומתכפר", "עושה", "תמורה", "והתורם", "משלו", "על", "של", "חבירו", "טובת", "הנאה", "שלו"]

def words : List String := paragraph5 ++ paragraph6
abbrev canSubstitute (heirs : Nat) : Bool := heirs == 1
abbrev addsFifth (isConsecrator redeems : Bool) := isConsecrator && redeems

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 5).take 2 = ["אשי", "ומינה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 26).take 2 = ["אבהו", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 29).take 2 = ["יוחנן", "המקדיש"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 4 = ["היינו", "דחד", "מיהא", "מימר"]) ∧
    (canSubstitute 1 = true ∧ canSubstitute 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 30).take 3 = ["המקדיש", "מוסיף", "חומש"]) ∧
    (addsFifth true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HeirsAndSubstitution
