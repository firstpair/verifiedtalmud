import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 44a:3. A permitted disposal would establish a precedent for fertile soil only if the site could support vegetation. The objection denies precisely that premise. Compare a general permission with permission confined to barren ground. The proposed rules yield identical decisions exactly at a site without growth. -/
namespace Talmud.YoseAndTheKidronObjection
open Catalog

def words : List String := ["אמר", "להם", "רבי", "יוסי", "והלא", "כבר", "נאמר", "(דברי", "הימים", "ב", "טו,", "טז)", "וגם", "את", "מעכה", "אמו", "הסירה", "מגבירה", "אשר", "עשתה", "מפלצתה", "וגו'", "וידק", "וישרף", "בנחל", "קדרון", "אמר", "לו", "משם", "ראיה", "נחל", "קדרון", "אינו", "מגדל", "צמחין"]

def establishes (permission growth : Bool) := permission && growth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["רבי", "יוסי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «maacah-of-asas-court» then decide ((words.drop 14).take 1 = ["מעכה"]) else
  if p = «asa» then decide ((words.drop 22).take 4 = ["וידק", "וישרף", "בנחל", "קדרון"]) else
  false

theorem textualCase (p : Bool) :
    (participant «maacah-of-asas-court» = true ∧
     participant «asa» = true) ∧
    ((inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 4 = ["וידק", "וישרף", "בנחל", "קדרון"] ∧
     (words.drop 30).take 5 = ["נחל", "קדרון", "אינו", "מגדל", "צמחין"]) ∧
    (establishes p true ≠ establishes p false ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (g : Bool) :
    (participant «maacah-of-asas-court» = true ∧
     participant «asa» = true) ∧
    ((inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 26).take 9 = ["אמר", "לו", "משם", "ראיה", "נחל", "קדרון", "אינו", "מגדל", "צמחין"]) ∧
    ((true = !g) ↔ g = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.YoseAndTheKidronObjection
