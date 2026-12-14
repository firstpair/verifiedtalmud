import VerifiedTalmud.Catalog
/-! 18b:8–9. The flag marks Rabbi Eliezer’s view, against the Rabbis, as Rabbi Zeira assigns the two sources. One who brings his property into a doubt also brings himself. The Rabbis, who include the koy, are the ones who do so. -/
namespace Talmud.KoyAndDoubt
open Catalog

def paragraph8 : List String := ["אמר", "רבי", "זירא", "לא", "קשיא", "הא", "רבי", "אליעזר", "הא", "רבנן", "דתניא", "המקדיש", "חייתו", "ובהמתו", "הקדיש", "את", "הכוי", "רבי", "אליעזר", "אומר", "לא", "הקדיש", "את", "הכוי"]
def paragraph9 : List String := ["מאן", "דאמר", "ממונו", "מעייל", "לספיקא", "גופיה", "נמי", "מעייל", "ומאן", "דאמר", "ממונו", "לא", "מעייל", "לספיקא", "גופיה", "(נמי)"]

def words : List String := paragraph8 ++ paragraph9
abbrev koyIncluded (eliezerView : Bool) := !eliezerView
abbrev bodyEntersDoubt (propertyEntersDoubt : Bool) := propertyEntersDoubt

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 7 = ["רבי", "אליעזר", "אומר", "לא", "הקדיש", "את", "הכוי"]) ∧
    (koyIncluded e = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 26).take 6 = ["ממונו", "מעייל", "לספיקא", "גופיה", "נמי", "מעייל"]) ∧
    (bodyEntersDoubt p = koyIncluded (!p)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.KoyAndDoubt
