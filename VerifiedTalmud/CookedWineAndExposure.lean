import VerifiedTalmud.Catalog
/-! 30a:4. Exposed wine is forbidden for fear of snake venom, but cooked wine is not subject to the rule. The first flag says the wine was exposed, the second that it was cooked. רשב״ל is Rabbi Shimon ben Lakish. Rabbi Yishmael ben Zirud, who relayed it, is not in the catalog. Rabbi Yannai bar Yishmael motioned: upon me and upon my neck. The first flag says the ruling was reported in a chain, the second that he vouched for it. -/
namespace Talmud.CookedWineAndExposure
open Catalog

def words : List String := ["רבי", "ינאי", "בר", "ישמעאל", "חלש", "על", "לגביה", "ר'", "ישמעאל", "בן", "זירוד", "ורבנן", "לשיולי", "ביה", "יתבי", "וקא", "מבעיא", "להו", "יין", "מבושל", "יש", "בו", "משום", "גילוי", "או", "אין", "בו", "משום", "גילוי", "אמר", "להו", "ר'", "ישמעאל", "בן", "זירוד", "הכי", "אמר", "רשב\"ל", "משום", "גברא", "רבה", "ומנו", "ר'", "חייא", "יין", "מבושל", "אין", "בו", "משום", "גילוי", "אמרו", "ליה", "נסמוך", "מחוי", "להו", "ר'", "ינאי", "בר", "ישמעאל", "עלי", "ועל", "צוארי"]

abbrev forbiddenExposed (exposed cooked : Bool) : Bool := exposed && !cooked
abbrev mayRely (reportedChain affirmed : Bool) : Bool := reportedChain && affirmed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai-b-yishmael» then decide ((words.drop 0).take 5 = ["רבי", "ינאי", "בר", "ישמעאל", "חלש"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 35).take 3 = ["הכי", "אמר", "רשב\"ל"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 41).take 3 = ["ומנו", "ר'", "חייא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yannai-b-yishmael» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 44).take 6 = ["יין", "מבושל", "אין", "בו", "משום", "גילוי"]) ∧
    (forbiddenExposed e true = false ∧ forbiddenExposed true false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yannai-b-yishmael» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 53).take 9 = ["מחוי", "להו", "ר'", "ינאי", "בר", "ישמעאל", "עלי", "ועל", "צוארי"]) ∧
    (mayRely true true = true ∧ mayRely r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CookedWineAndExposure
