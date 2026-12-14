import VerifiedTalmud.Catalog
/-! 14:3:6. The flags mark whispering a charm and passing an object over the eye. The incident of Rabbi Akiva illustrates the second treatment. The model lists only the two named for the eye. -/
namespace Talmud.EyeRemedyOnShabbat
open Catalog

def words : List String := ["לוֹחֲשִׁין", "לָעַיִן", "וּלְמֵעַיִים", "וְלִנְחָשִׁים", "וּלְעַקְרַבִּים", "וּמַעֲבִירִין", "עַל", "הָעַיִן", "בַּשַּׁבָּת.", "מַעֲשֶׂה", "בְּירִבִּי", "עֲקִיבָה", "שֶׁאָחַזְתּוֹ", "הָעַיִן", "וְהֶעֱבִירוּ", "עָלָיו", "כֵּלִים", "בַּשַּׁבָּת."]

abbrev eyeCare (whisper pass : Bool) := whisper || pass

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 11).take 1 = ["עֲקִיבָה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 2 = ["לוֹחֲשִׁין", "לָעַיִן"]) ∧
    (eyeCare true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 4 = ["וּמַעֲבִירִין", "עַל", "הָעַיִן", "בַּשַּׁבָּת."] ∧
     (words.drop 14).take 4 = ["וְהֶעֱבִירוּ", "עָלָיו", "כֵּלִים", "בַּשַּׁבָּת."]) ∧
    (eyeCare w p = false ↔ w = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

end Talmud.EyeRemedyOnShabbat
