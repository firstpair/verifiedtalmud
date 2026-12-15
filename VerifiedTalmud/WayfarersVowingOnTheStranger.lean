import VerifiedTalmud.Catalog
/-! 32b:7–8. Each traveller vows to be a nazirite on a different claim about the stranger. View 0 is Beit Shammai, 1 Beit Hillel, 2 Rabbi Tarfon (written ר"ט, as the English reads); the flag marks a vow whose claim came true. Beit Hillel make a nazirite only of the one whose words were not fulfilled. Beit Shammai say all of them are nazirites; Rabbi Tarfon says none of them is, whether or not his words came true. -/
namespace Talmud.WayfarersVowingOnTheStranger
open Catalog

def paragraph7 : List String := ["מתני׳", "היו", "מהלכין", "בדרך", "ואחד", "בא", "כנגדן", "אמר", "אחד", "מהן", "הריני", "נזיר", "שזה", "פלוני", "ואחד", "אמר", "הריני", "נזיר", "שאין", "זה", "פלוני", "הריני", "נזיר", "שאחד", "מכם", "נזיר", "שאין", "אחד", "מכם", "נזיר", "ששניכם", "נזירים", "שכולכם", "נזירים"]
def paragraph8 : List String := ["בית", "שמאי", "אומרים", "כולן", "נזירין", "וב\"ה", "אומרים", "אינו", "נזיר", "אלא", "מי", "שלא", "נתקיימו", "דבריו", "ור\"ט", "אומר", "אין", "אחד", "מהם", "נזיר"]

def words : List String := paragraph7 ++ paragraph8
abbrev nazir (view : Nat) (fulfilled : Bool) : Bool := if view = 0 then true else if view = 1 then !fulfilled else false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 48).take 2 = ["ור\"ט", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 10).take 4 = ["הריני", "נזיר", "שזה", "פלוני"]) ∧
    (nazir 1 false = true ∧ nazir 1 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 50).take 4 = ["אין", "אחד", "מהם", "נזיר"]) ∧
    (nazir 0 f = true ∧ nazir 2 f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WayfarersVowingOnTheStranger
