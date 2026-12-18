import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 13:3:1. On the first view the sons inherit a large estate and go begging when it is small. Admon objects that a son should not lose because he is male. -/
namespace Talmud.SonsAndDaughtersSmallEstate
open Catalog

def words : List String := ["משנה:", "אַדְמוֹן", "אָמַר", "שִׁבְעָה.", "מִי", "שֶׁמֵּת", "וְהִנִּיחַ", "בָּנִים", "וּבָנוֹת", "בִּזְמַן", "שֶׁהַנְּכָסִים", "מְרוּבִּין", "הַבָּנִים", "יוֹרְשִׁים", "וְהַבָּנוֹת", "יִזּוֹנוּ.", "נְכָסִים", "מוּעָטִים", "הַבָּנוֹת", "יִזּוֹנוֹת", "וְהַבָּנִים", "יִשְׁאֲלוּ", "עַל", "הַפְּתָחִים.", "אַדְמוֹן", "אוֹמֵר.", "בִּשְׁבִיל", "שֶׁאֲנִי", "זָכָר", "הִפְסַדְתִּי.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "רוֹאֶה", "אֲנִי", "אֶת", "דִּבְרֵי", "אַדְמוֹן."]

abbrev sonsShare (admonView largeEstate : Bool) := admonView || largeEstate

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 1).take 1 = ["אַדְמוֹן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 31).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (l : Bool) :
    (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    ((inPassage «admon» = true ∧
     (words.drop 16).take 7 = ["נְכָסִים", "מוּעָטִים", "הַבָּנוֹת", "יִזּוֹנוֹת", "וְהַבָּנִים", "יִשְׁאֲלוּ", "עַל"]) ∧
    (sonsShare false l = true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    ((inPassage «admon» = true ∧
     (words.drop 26).take 3 = ["בִּשְׁבִיל", "שֶׁאֲנִי", "זָכָר"]) ∧
    (sonsShare true l = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SonsAndDaughtersSmallEstate
