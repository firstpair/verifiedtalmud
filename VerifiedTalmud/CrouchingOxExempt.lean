import VerifiedTalmud.Catalog
/-! 48a:13–14. The flag marks damage done by crouching. The dung counts as a pit, and the flag marks damage to vessels. -/
namespace Talmud.CrouchingOxExempt
open Catalog

def paragraph13 : List String := ["ואמר", "רבא", "הכניס", "שורו", "לחצר", "בעל", "הבית", "שלא", "ברשות", "והזיק", "את", "בעל", "הבית", "או", "בעל", "הבית", "הוזק", "בו", "חייב", "רבץ", "פטור"]
def paragraph14 : List String := ["ומשום", "דרבץ", "פטור", "אמר", "רב", "פפא", "מאי", "רבץ", "שהרביץ", "גללים", "ונטנפו", "כליו", "של", "בעל", "הבית", "דהויא", "גללים", "בור", "ולא", "מצינו", "בור", "שחייב", "בו", "את", "הכלים"]

def words : List String := paragraph13 ++ paragraph14
abbrev liable (crouched : Bool) := !crouched
abbrev pitLiable (vessels : Bool) := !vessels

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["ואמר", "רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 25).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 18).take 3 = ["חייב", "רבץ", "פטור"]) ∧
    (liable c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 39).take 7 = ["ולא", "מצינו", "בור", "שחייב", "בו", "את", "הכלים"]) ∧
    (pitLiable v = false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.CrouchingOxExempt
