import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 49b:12–13. The first flag marks the wife going to market and the second Rabbi Yehuda going to pray; the one cloak served whichever went out. Rabbi Yehuda is the Tanna Rabbi Yehuda bar Ilai. The first flag marks having a garment fit for the gathering and the second accepting the cloak that was sent. He had none and refused the gift, so he did not come. Rabban Shimon ben Gamliel, the Nasi of Rabbi Yehuda’s time, is taken as the second of that name. -/
namespace Talmud.OneCloakForWifeAndSage
open Catalog

def paragraph12 : List String := ["דביתהו", "דרבי", "יהודה", "נפקת", "נקטת", "עמרא", "עבדה", "גלימא", "דהוטבי", "כד", "נפקת", "לשוקא", "מיכסיא", "ביה", "וכד", "נפיק", "רבי", "יהודה", "לצלויי", "הוה", "מיכסי", "ומצלי", "וכד", "מיכסי", "ביה", "הוה", "מברך", "ברוך", "שעטני", "מעיל"]
def paragraph13 : List String := ["זימנא", "חדא", "גזר", "רבן", "שמעון", "בן", "גמליאל", "תעניתא", "ר'", "יהודה", "לא", "אתא", "לבי", "תעניתא", "אמרין", "ליה", "לא", "אית", "ליה", "כסויא", "שדר", "ליה", "גלימא", "ולא", "קביל"]

def words : List String := paragraph12 ++ paragraph13
abbrev cloakInUse (wifeAtMarket husbandPraying : Bool) := wifeAtMarket || husbandPraying
abbrev attendsFast (ownGarment acceptsGift : Bool) := ownGarment || acceptsGift

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["דרבי", "יהודה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 33).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «wife-of-yehuda-nedarim-49b» then decide ((paragraph12.drop 0).take 3 = ["דביתהו", "דרבי", "יהודה"]) else
  false

theorem textualCase (w h : Bool) :
    (participant «wife-of-yehuda-nedarim-49b» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 14).take 8 = ["וכד", "נפיק", "רבי", "יהודה", "לצלויי", "הוה", "מיכסי", "ומצלי"]) ∧
    (cloakInUse w h = true ↔ w = true ∨ h = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases w <;> cases h <;> decide

theorem consequence (o a : Bool) :
    (participant «wife-of-yehuda-nedarim-49b» = true) ∧
    ((inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 50).take 5 = ["שדר", "ליה", "גלימא", "ולא", "קביל"]) ∧
    (attendsFast false false = false ∧ attendsFast true a = true ∧ attendsFast o true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

end Talmud.OneCloakForWifeAndSage
