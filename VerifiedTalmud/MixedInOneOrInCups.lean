import VerifiedTalmud.Catalog
/-! 81a:1–2. The first flag records blood kept in separate cups; the second an extra placement of blood. Mixed into one, there is no separate addition. Rava says they agree where the blood is mixed and disagree about cups, where Rabbi Eliezer views one cup as if it were the other. -/
namespace Talmud.MixedInOneOrInCups
open Catalog

def paragraph1 : List String := ["וכי", "תימא", "ה\"נ", "בנתערב", "באחת", "אי", "הכי", "אמר", "לו", "רבי", "יהושע", "הרי", "הוא", "עובר", "על", "בל", "תוסיף", "הכא", "בל", "תוסיף", "מהיכא"]
def paragraph2 : List String := ["אלא", "אמר", "רבא", "בבלול", "לא", "פליגי", "כי", "פליגי", "בכוסות", "לר\"א", "אית", "ליה", "רואין", "לרבנן", "לית", "להו", "רואין"]

def words : List String := paragraph1 ++ paragraph2
abbrev balTosif (separateCups extraPlacement : Bool) := separateCups && extraPlacement
abbrev disagree (mixed cups : Bool) := !mixed && cups

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 7).take 4 = ["אמר", "לו", "רבי", "יהושע"]) else
  if p = «rava» then decide ((words.drop 21).take 3 = ["אלא", "אמר", "רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["הרי", "הוא", "עובר", "על", "בל", "תוסיף"]) ∧
    (balTosif s false = false ∧ balTosif true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rava» = true ∧
     (words.drop 24).take 6 = ["בבלול", "לא", "פליגי", "כי", "פליגי", "בכוסות"]) ∧
    (disagree true c = false ∧ disagree false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MixedInOneOrInCups
