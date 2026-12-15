import VerifiedTalmud.Catalog
/-! 95b:17. Preserve the school formula without choosing a personal namesake. The aligned terms are upper arm and crown. Read the answer to where as the description following the school attribution. -/
namespace Talmud.TwoLocationsAndTheCrownGloss
open Catalog

def words : List String := ["תנא", "דבי", "מנשה", "(דברים", "ו,", "ח)", "על", "ידך", "זו", "קיבורת", "בין", "עיניך", "זו", "קדקד", "היכא", "אמרי", "דבי", "רבי", "ינאי", "מקום", "שמוחו", "של", "תינוק", "רופס"]

abbrev arm := (words.drop 6).take 4
abbrev headSite := (words.drop 10).take 4
abbrev refinement := words.drop 19

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 17).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 3 = ["תנא", "דבי", "מנשה"] ∧
     (words.drop 6).take 8 = ["על", "ידך", "זו", "קיבורת", "בין", "עיניך", "זו", "קדקד"]) ∧
    (arm = ["על","ידך","זו","קיבורת"] ∧ headSite = ["בין","עיניך","זו","קדקד"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 14).take 10 = ["היכא", "אמרי", "דבי", "רבי", "ינאי", "מקום", "שמוחו", "של", "תינוק", "רופס"]) ∧
    (refinement = ["מקום","שמוחו","של","תינוק","רופס"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoLocationsAndTheCrownGloss
