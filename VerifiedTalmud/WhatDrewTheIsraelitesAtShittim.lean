import VerifiedTalmud.Catalog
/-! 106a:13. Naked women met them. The Hebrew reads Rabbi Elazar, whom the English gives as Rabbi Eliezer; he is left unnamed, as the passage does not settle which Tanna is meant. The first flag is the meeting with naked women; the second the emissions. They all had seminal emissions, reading vatikrena from keri; either reading supplies a cause. Rabbi Yehoshua is taken to be Rabbi Yehoshua ben Ḥananya. -/
namespace Talmud.WhatDrewTheIsraelitesAtShittim
open Catalog

def words : List String := ["ותקראן", "לעם", "לזבחי", "אלהיהן", "רבי", "אלעזר", "אומר", "ערומות", "פגעו", "בהן", "רבי", "יהושע", "אומר", "שנעשו", "כולן", "בעלי", "קריין"]

abbrev drawnBy (nakedWomen emissions : Bool) : Bool := nakedWomen || emissions

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 10).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 7).take 3 = ["ערומות", "פגעו", "בהן"]) ∧
    (drawnBy true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 13).take 4 = ["שנעשו", "כולן", "בעלי", "קריין"]) ∧
    (drawnBy n true = true ∧ drawnBy false false = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.WhatDrewTheIsraelitesAtShittim
