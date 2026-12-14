import VerifiedTalmud.Catalog
/-! 125b:3. The flags mark that he forgot the stone there and Rabbah’s version of Rabbi Yoḥanan’s statement. 0 means he may tilt it; both versions allow it only when he forgot. The same flags. In Rabbah’s report from Rabbi Ami the stone becomes a base for a forbidden object (1); in Rav Yosef’s report from Rabbi Asi it becomes a cover for the barrel (2). Rabbah is taken as Rabbah bar Naḥmani, Rav Yosef as Rav Yosef bar Ḥiyya. -/
namespace Talmud.StoneOnTheMouthOfTheBarrel
open Catalog

def words : List String := ["גמ׳", "תנן", "התם", "אבן", "שעל", "פי", "החבית", "מטה", "על", "צידה", "והיא", "נופלת", "אמר", "רבה", "א\"ר", "אמי", "א\"ר", "יוחנן", "לא", "שנו", "אלא", "בשוכח", "אבל", "במניח", "נעשה", "בסיס", "לדבר", "האסור", "ורב", "יוסף", "א\"ר", "אסי", "א\"ר", "יוחנן", "לא", "שנו", "אלא", "בשוכח", "אבל", "במניח", "נעשה", "כיסוי", "להחבית"]

abbrev status (forgot rabbahVersion : Bool) : Nat := if forgot then 0 else if rabbahVersion then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 11).take 3 = ["נופלת", "אמר", "רבה"]) else
  if p = «rabbi-ammi» then decide ((words.drop 15).take 1 = ["אמי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 5 = ["יוחנן", "לא", "שנו", "אלא", "בשוכח"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 28).take 2 = ["ורב", "יוסף"]) else
  if p = «rabbi-assi» then decide ((words.drop 31).take 1 = ["אסי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 3).take 9 = ["אבן", "שעל", "פי", "החבית", "מטה", "על", "צידה", "והיא", "נופלת"]) ∧
    (status true r = 0) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 40).take 3 = ["נעשה", "כיסוי", "להחבית"]) ∧
    (status false true = 1 ∧ status false false = 2 ∧ status false b = (if b then 1 else 2)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.StoneOnTheMouthOfTheBarrel
