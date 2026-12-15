import VerifiedTalmud.Catalog
/-! 38a:11. The first flag marks a mitzva commanded before entering the land, the second the listed exceptions. Rabbi Elazar son of Rabbi Shimon begins here; his statement, continued at 38b:1, is that a mitzva commanded before entry applies outside the land as well. The flags are as before. In the continuation (38b:1) a mitzva commanded after entry applies only in the land, unless it is an exception (abrogation of debts, emancipation of slaves). -/
namespace Talmud.RabbiElazarSonOfRabbiShimonOnMitzvotAbroad
open Catalog

def words : List String := ["רבי", "אלעזר", "ברבי", "שמעון", "אומר"]

abbrev appliesAbroad (commandedBeforeEntry exception : Bool) : Bool := commandedBeforeEntry || exception

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 0).take 4 = ["רבי", "אלעזר", "ברבי", "שמעון"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 0).take 4 = ["רבי", "אלעזר", "ברבי", "שמעון"]) ∧
    (appliesAbroad true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 2).take 3 = ["ברבי", "שמעון", "אומר"]) ∧
    (appliesAbroad false e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RabbiElazarSonOfRabbiShimonOnMitzvotAbroad
