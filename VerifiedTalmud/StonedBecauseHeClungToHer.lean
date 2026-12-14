import VerifiedTalmud.Catalog
/-! 80a:5. The first flag marks certainty that he was her son, the second that he clung to her. The court acted on the presumption from his clinging, not on certainty. The list runs from the reporter back: Rabbi Shimon ben Pazi, Rabbi Yehoshua ben Levi, Bar Kappara. -/
namespace Talmud.StonedBecauseHeClungToHer
open Catalog

def words : List String := ["א\"ר", "שמעון", "בן", "פזי", "אמר", "רבי", "יהושע", "בן", "לוי", "משום", "בר", "קפרא", "מעשה", "באשה", "שבאת", "לירושלים", "ותינוק", "מורכב", "לה", "על", "כתיפה", "והגדילתו", "ובא", "עליה", "והביאום", "לבית", "דין", "וסקלום", "לא", "מפני", "שבנה", "ודאי", "אלא", "מפני", "שכרוך", "אחריה"]

abbrev stonedFor (_certainlyHerSon clungToHer : Bool) := clungToHer
def chain : List Person := [«rabbi-shimon-b-pazzi», «rabbi-yehoshua-b-levi», «bar-kappara»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 1).take 3 = ["שמעון", "בן", "פזי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 5).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «bar-kappara» then decide ((words.drop 9).take 3 = ["משום", "בר", "קפרא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 28).take 8 = ["לא", "מפני", "שבנה", "ודאי", "אלא", "מפני", "שכרוך", "אחריה"]) ∧
    (stonedFor c true = true ∧ stonedFor c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 4).take 8 = ["אמר", "רבי", "יהושע", "בן", "לוי", "משום", "בר", "קפרא"]) ∧
    (chain.length = 3 ∧ chain.head? = some «rabbi-shimon-b-pazzi» ∧ chain.getLast? = some «bar-kappara») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StonedBecauseHeClungToHer
