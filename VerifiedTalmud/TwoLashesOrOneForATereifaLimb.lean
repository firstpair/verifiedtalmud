import VerifiedTalmud.Catalog
/-! 103a:1–3. The first flag marks Rabbi Yoḥanan’s view, the second a limb and flesh taken from two animals. Rabbi Yoḥanan imposes two sets, Reish Lakish one. Rav Yosef says that with two animals everyone agrees he is liable twice; the dispute concerns one animal. -/
namespace Talmud.TwoLashesOrOneForATereifaLimb
open Catalog

def paragraph1 : List String := ["אכל", "אבר", "מן", "החי", "מן", "הטרפה", "ר'", "יוחנן", "אמר", "חייב", "שתים", "ור'", "שמעון", "בן", "לקיש", "אמר", "אינו", "חייב", "אלא", "אחת"]
def paragraph2 : List String := ["בשלמא", "לר'", "יוחנן", "ניחא", "אלא", "לר'", "שמעון", "בן", "לקיש", "קשיא"]
def paragraph3 : List String := ["אמר", "רב", "יוסף", "לא", "קשיא", "כאן", "בבהמה", "אחת", "כאן", "בשתי", "בהמות", "בשתי", "בהמות", "מיחייב", "שתים", "בבהמה", "אחת", "פליגי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev lashes (yochananView twoAnimals : Bool) : Nat := if yochananView || twoAnimals then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 30).take 3 = ["אמר", "רב", "יוסף"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 9).take 2 = ["חייב", "שתים"]) ∧
    (lashes true t = 2 ∧ lashes false false = 1) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 35).take 6 = ["כאן", "בבהמה", "אחת", "כאן", "בשתי", "בהמות"]) ∧
    (lashes y true = 2) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.TwoLashesOrOneForATereifaLimb
