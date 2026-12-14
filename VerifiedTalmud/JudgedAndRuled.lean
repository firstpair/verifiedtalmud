import VerifiedTalmud.Catalog
/-! 59b:6. Rav Huna bar Ḥiyya reports from Rabbi Yirmeya bar Abba, who reports what Rav did. He judged a case following one tanna and ruled the halakha following another. The two tannaim are written as abbreviations and are not linked. -/
namespace Talmud.JudgedAndRuled
open Catalog

def words : List String := ["אמר", "רב", "הונא", "בר", "חייא", "א\"ר", "ירמיה", "בר", "אבא", "דן", "רב", "כר\"מ", "ופסק", "הלכתא", "כר\"ש"]

def link (p : Person) : Nat := if p = «rav-huna-b-chiya» then 1 else if p = «rav-yirmeyah-b-abba» then 2 else if p = «rav» then 3 else 0
abbrev acts (judgedCase ruledHalakha : Bool) : Nat := judgedCase.toNat + ruledHalakha.toNat

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chiya» then decide ((words.drop 1).take 4 = ["רב", "הונא", "בר", "חייא"]) else
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 6).take 4 = ["ירמיה", "בר", "אבא", "דן"]) else
  if p = «rav» then decide ((words.drop 9).take 2 = ["דן", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-chiya» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "הונא", "בר", "חייא"]) ∧
    (link «rav-huna-b-chiya» < link «rav-yirmeyah-b-abba» ∧ link «rav-yirmeyah-b-abba» < link «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna-b-chiya» = true ∧
     inPassage «rav-yirmeyah-b-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 2 = ["ופסק", "הלכתא"]) ∧
    (acts true true = 2 ∧ acts true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JudgedAndRuled
