import VerifiedTalmud.Catalog
/-! 4:8:5. The first flag is holding the man still until the vat is drained. The other two concern the later report that he moved his hand. The third flag is drawing the wine off from beneath his hand, as the paragraph orders. The Rabbi Ḥanina who reports the movement is not identified here. -/
namespace Talmud.GentileFallenIntoTheVat
open Catalog

def words : List String := ["אֲרָמַיָיא", "נְפַל", "לְגוֹבָא.", "אֲתַא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "הוּנָא.", "אָמַר.", "כּוֹבְשִׁין", "עָלָיו", "עַד", "דְּתִזְחֲלוּן", "גּוֹבָה.", "אָמַר", "רִבִּי", "חֲנִינָה.", "יָדָא", "אוֹשִׁיט.", "אָמַר.", "אַיְיתוֹן", "נִיצְרִין", "וְזָלְפוּן", "מִתּוּתֵי", "יָדֵיהּ."]

abbrev wineKept (restrained handMoved shieldedBelow : Bool) := restrained && (!handMoved || shieldedBelow)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-huna» then decide ((words.drop 6).take 2 = ["רִבִּי", "הוּנָא."]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rebbi-huna» = true ∧
     (words.drop 9).take 4 = ["כּוֹבְשִׁין", "עָלָיו", "עַד", "דְּתִזְחֲלוּן"]) ∧
    (wineKept r false s = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rebbi-huna» = true ∧
     (words.drop 20).take 4 = ["אַיְיתוֹן", "נִיצְרִין", "וְזָלְפוּן", "מִתּוּתֵי"]) ∧
    (wineKept true true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GentileFallenIntoTheVat
