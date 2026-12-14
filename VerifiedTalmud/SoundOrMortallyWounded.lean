import VerifiedTalmud.Catalog
/-! 7a:10. Rabbi Yoḥanan and Rabbi Elazar, taken as ben Pedat, explain how Rabbi Tarfon and Rabbi Akiva would have questioned the witnesses. Only a conviction together with knowledge that the victim was sound leads to execution. -/
namespace Talmud.SoundOrMortallyWounded
open Catalog

def words : List String := ["רבי", "טרפון", "ורבי", "עקיבא", "אומרים", "אילו", "היינו", "וכו':", "היכי", "הוו", "עבדי", "רבי", "יוחנן", "ורבי", "אלעזר", "דאמרי", "תרוייהו", "ראיתם", "טריפה", "הרג", "שלם", "הרג"]

abbrev executed (convicted knownSound : Bool) : Bool := convicted && knownSound

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 0).take 4 = ["רבי", "טרפון", "ורבי", "עקיבא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 2).take 3 = ["ורבי", "עקיבא", "אומרים"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 4 = ["רבי", "יוחנן", "ורבי", "אלעזר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 13).take 4 = ["ורבי", "אלעזר", "דאמרי", "תרוייהו"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 17).take 5 = ["ראיתם", "טריפה", "הרג", "שלם", "הרג"]) ∧
    (executed c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 3 = ["היכי", "הוו", "עבדי"]) ∧
    (executed true true = true ∧ executed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoundOrMortallyWounded
