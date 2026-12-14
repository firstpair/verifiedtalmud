import VerifiedTalmud.Catalog
/-! 21b:7. The first flag marks orphans who sold first, the second a small estate whose proceeds would otherwise feed the daughters. What they sold stays sold, which is why the adviser is called wicked. Rabbi Asi is identified with the amora who cites Rabbi Yoḥanan; the identification is assumed. One defines the conniving wicked man; one rules that the orphans’ sale stands. -/
namespace Talmud.AdvisingOrphansToSellSmallEstate
open Catalog

def words : List String := ["רבי", "אסי", "אמר", "רבי", "יוחנן", "זה", "המשיא", "עצה", "למכור", "בנכסים", "מועטין", "דאמר", "רבי", "אסי", "א\"ר", "יוחנן", "יתומים", "שקדמו", "ומכרו", "בנכסים", "מועטין", "מה", "שמכרו", "מכרו"]

abbrev saleStands (orphansSoldFirst smallEstate : Bool) := orphansSoldFirst || !smallEstate
abbrev citations (first second : Nat) : Nat := first + second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 0).take 4 = ["רבי", "אסי", "אמר", "רבי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 4 = ["אמר", "רבי", "יוחנן", "זה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 8 = ["יתומים", "שקדמו", "ומכרו", "בנכסים", "מועטין", "מה", "שמכרו", "מכרו"]) ∧
    (saleStands true true = true ∧ saleStands false true = false ∧ saleStands o false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 5 = ["דאמר", "רבי", "אסי", "א\"ר", "יוחנן"]) ∧
    (a = 1 → b = 1 → citations a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold citations
  omega

end Talmud.AdvisingOrphansToSellSmallEstate
