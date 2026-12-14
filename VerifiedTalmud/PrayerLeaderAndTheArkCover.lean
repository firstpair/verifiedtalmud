import VerifiedTalmud.Catalog
/-! 39b:7. He may not uncover the ark’s covering in public, out of respect for the congregation. The flag marks doing it in public. Rabbi Tanḥum citing Rabbi Yehoshua ben Levi. -/
namespace Talmud.PrayerLeaderAndTheArkCover
open Catalog

def words : List String := ["ואמר", "רבי", "תנחום", "אמר", "רבי", "יהושע", "בן", "לוי", "אין", "שליח", "צבור", "רשאי", "להפשיט", "את", "התיבה", "בצבור", "מפני", "כבוד", "צבור"]

abbrev mayUncover (inPublic : Bool) : Bool := !inPublic
abbrev citing (p : Person) : Person := if p = «rabbi-tanchum» then «rabbi-yehoshua-b-levi» else p

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanchum» then decide ((words.drop 0).take 3 = ["ואמר", "רבי", "תנחום"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 3).take 5 = ["אמר", "רבי", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tanchum» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 8).take 8 = ["אין", "שליח", "צבור", "רשאי", "להפשיט", "את", "התיבה", "בצבור"]) ∧
    (mayUncover true = false ∧ mayUncover false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-tanchum» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 16).take 3 = ["מפני", "כבוד", "צבור"]) ∧
    (citing «rabbi-tanchum» = «rabbi-yehoshua-b-levi» ∧ citing «rabbi-yehoshua-b-levi» = «rabbi-yehoshua-b-levi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrayerLeaderAndTheArkCover
