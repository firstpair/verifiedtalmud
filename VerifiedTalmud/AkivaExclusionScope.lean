import VerifiedTalmud.Catalog
/-! 1:1:11. Compare the stringent possibility Rabbi Akiva considers with the sages’ restriction of the proof to judicial exclusion. The first is a proposal. The example is compatible with both scopes. A nonjudicial case separates them. -/
namespace Talmud.AkivaExclusionScope
open Catalog

def words : List String := ["מְנוּדֶּה", "אֲנִי", "לָךְ.", "רִבִּי", "עֲקִיבָה", "הָיָה", "חוֹכֵךְ", "בָּזֶה", "לְהַחֲמִיר.", "לוֹסַר", "אֶת", "כָּל", "נְכָסָיו.", "כְּמַה", "דְאַתֲּ", "מַר", "יָחֳרַם", "כָּל", "רְכוּשׁוֹ", "וְהוּא", "יִבָּדֵל", "מִקְּהַל", "הַגּוֹלָה.", "מַה", "עָבְדִין", "לָהּ", "רַבָּנִן.", "חוֹמֶר", "הוּא", "בְנִידּוּי", "בֵית", "דִּין."]

abbrev applies (broad court : Bool) := broad = true ∨ court = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 4).take 1 = ["עֲקִיבָה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 6 = ["רִבִּי", "עֲקִיבָה", "הָיָה", "חוֹכֵךְ", "בָּזֶה", "לְהַחֲמִיר."] ∧
     (words.drop 27).take 5 = ["חוֹמֶר", "הוּא", "בְנִידּוּי", "בֵית", "דִּין."]) ∧
    ((applies true c ∧ ¬ applies false c) ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 16).take 3 = ["יָחֳרַם", "כָּל", "רְכוּשׁוֹ"] ∧
     (words.drop 27).take 5 = ["חוֹמֶר", "הוּא", "בְנִידּוּי", "בֵית", "דִּין."]) ∧
    ((∀ b : Bool, applies b c) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AkivaExclusionScope
