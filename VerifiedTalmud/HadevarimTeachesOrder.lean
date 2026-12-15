import VerifiedTalmud.Catalog
/-! 13a:30–31. The flags mark a derivation from “and they shall be” and one from “the words”. The Rabbis need “and they shall be” for the rule of order. Rabbi (Yehuda HaNasi) derives it from “the words” in place of “words”; the Rabbis do not expound the definite article. Without either derivation the rule would have no source. -/
namespace Talmud.HadevarimTeachesOrder
open Catalog

def paragraph30 : List String := ["ולרבנן", "נמי", "הא", "כתיב", "והיו", "ההוא", "מבעי", "להו", "שלא", "יקרא", "למפרע"]
def paragraph31 : List String := ["ורבי", "שלא", "יקרא", "למפרע", "מנא", "ליה", "נפקא", "ליה", "מדברים", "הדברים", "ורבנן", "דברים", "הדברים", "לא", "דרשי"]

def words : List String := paragraph30 ++ paragraph31
abbrev orderRequired (fromVehayu fromHadevarim : Bool) : Bool := fromVehayu || fromHadevarim
abbrev sage : Person := «rabi»

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 11).take 1 = ["ורבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 6 = ["ההוא", "מבעי", "להו", "שלא", "יקרא", "למפרע"]) ∧
    (orderRequired true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 17).take 4 = ["נפקא", "ליה", "מדברים", "הדברים"]) ∧
    (sage = «rabi» ∧ orderRequired false true = true ∧ orderRequired false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HadevarimTeachesOrder
