import VerifiedTalmud.Catalog
/-! 73b:1–2. The first flag marks Reish Lakish’s version of the dispute, the second Rabbi Meir’s own view that a limb of a fetus and a limb of the animal are alike. On that version Rabbi Meir spoke according to the Rabbis’ view. On Rabbi Yoḥanan’s version the statement fits neither view; the Gemara leaves it as a difficulty. -/
namespace Talmud.FetusLimbAndAnimalLimbForReishLakish
open Catalog

def paragraph1 : List String := ["בשלמא", "לרבי", "שמעון", "בן", "לקיש", "לדבריהם", "קאמר", "להו", "לדידי", "לא", "שנא", "אבר", "דעובר", "ולא", "שנא", "אבר", "דבהמה", "כי", "הדדי", "נינהו"]
def paragraph2 : List String := ["אלא", "לרבי", "יוחנן", "קשיא"]

def words : List String := paragraph1 ++ paragraph2
abbrev fitsRabbiMeir (lakishVersion fetusLimbLikeAnimalLimb : Bool) : Bool := lakishVersion && fetusLimbLikeAnimalLimb

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 12 = ["לדידי", "לא", "שנא", "אבר", "דעובר", "ולא", "שנא", "אבר", "דבהמה", "כי", "הדדי", "נינהו"]) ∧
    (fitsRabbiMeir true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 4 = ["אלא", "לרבי", "יוחנן", "קשיא"]) ∧
    (fitsRabbiMeir false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.FetusLimbAndAnimalLimbForReishLakish
