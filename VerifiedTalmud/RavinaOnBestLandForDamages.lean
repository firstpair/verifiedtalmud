import VerifiedTalmud.Catalog
/-! 49b:2–3. Premise 1 is that by Torah law the damager’s land is appraised, which Ravina attributes to Rabbi Akiva; premise 2 is expounding the reason of a verse, which he attributes to Rabbi Shimon. In a Tannaitic setting ר"ש is taken as Rabbi Shimon bar Yoḥai. The first flag marks an injured party, the second the aim of deterring robbers and extortioners. Rabbi Shimon explains that a would-be robber will fear that the court will take his best field. -/
namespace Talmud.RavinaOnBestLandForDamages
open Catalog

def paragraph2 : List String := ["רבינא", "אמר", "לעולם", "מתני'", "ר\"ע", "היא", "דאמר", "מדאורייתא", "בדמזיק", "שיימינן", "ור\"ש", "היא", "דדריש", "טעמא", "דקרא", "ומה", "טעם", "קאמר", "מה", "טעם", "הניזקין", "שמין", "להן", "בעידית", "מפני", "תיקון", "העולם"]
def paragraph3 : List String := ["דתניא", "אמר", "ר\"ש", "מפני", "מה", "אמרו", "הניזקין", "שמין", "להן", "בעידית", "מפני", "הגזלנים", "ומפני", "החמסנין", "כדי", "שיאמר", "אדם", "למה", "אני", "גוזל", "ולמה", "אני", "חומס", "למחר", "ב\"ד", "יורדין", "לנכסי", "ונוטלין", "שדה", "נאה", "שלי", "וסומכים", "על", "מה", "שכתוב", "בתורה", "מיטב", "שדהו", "ומיטב", "כרמו", "ישלם", "לפיכך", "אמרו", "הניזקין", "שמין", "להן", "בעידית"]

def words : List String := paragraph2 ++ paragraph3
def mishnaPremise (premise : Nat) : Option Person := if premise = 1 then some «rabbi-akiva» else if premise = 2 then some «shimon-bar-yochai» else none
abbrev bestLand (injured deterrence : Bool) := injured && deterrence

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["רבינא", "אמר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 4).take 2 = ["ר\"ע", "היא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 28).take 2 = ["אמר", "ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["דאמר", "מדאורייתא", "בדמזיק", "שיימינן"]) ∧
    (mishnaPremise 1 = some «rabbi-akiva» ∧ mishnaPremise 2 = some «shimon-bar-yochai» ∧ mishnaPremise 0 = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 37).take 4 = ["מפני", "הגזלנים", "ומפני", "החמסנין"]) ∧
    (bestLand true true = true ∧ bestLand true false = false ∧ bestLand false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RavinaOnBestLandForDamages
