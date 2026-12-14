import VerifiedTalmud.Catalog
/-! 103b:11. The first flag marks one pious from the outset, the second one who became pious later. The objection supposes he swore falsely and then repented. Every “pious man” is Rabbi Yehuda ben Bava or Rabbi Yehuda son of Rabbi Il’ai, and both were pious from the outset. -/
namespace Talmud.PiousFromTheOutset
open Catalog

def words : List String := ["וכי", "תימא", "דמישתבע", "והדר", "הוי", "חסיד", "והא", "כל", "היכא", "דאמרינן", "מעשה", "בחסיד", "אחד", "או", "רבי", "יהודה", "בן", "בבא", "או", "רבי", "יהודה", "ברבי", "אילעאי", "ורבי", "יהודה", "בן", "בבא", "ורבי", "יהודה", "ברבי", "אילעאי", "חסידים", "דמעיקרא", "הוו"]

abbrev sworeFalsely (piousFromStart laterRepented : Bool) : Bool := !piousFromStart && laterRepented

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-bava» then decide ((words.drop 14).take 5 = ["רבי", "יהודה", "בן", "בבא", "או"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 5 = ["רבי", "יהודה", "ברבי", "אילעאי", "ורבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-bava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 3 = ["והדר", "הוי", "חסיד"]) ∧
    (sworeFalsely false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p r : Bool) :
    (inPassage «rabbi-yehudah-b-bava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 3 = ["חסידים", "דמעיקרא", "הוו"]) ∧
    (sworeFalsely true r = false ∧ (sworeFalsely p r = true ↔ p = false ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> decide

end Talmud.PiousFromTheOutset
