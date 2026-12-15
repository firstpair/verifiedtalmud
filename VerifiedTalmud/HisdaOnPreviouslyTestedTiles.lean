import VerifiedTalmud.Catalog
/-! 4:7:2. Fix the intended use and vary whether the tiles have already been tested. Evaluate both teachings at the same testing status. Exactly one applies. -/
namespace Talmud.HisdaOnPreviouslyTestedTiles
open Catalog

def words : List String := ["הלכה:", "אֵין", "מְלַבְּנִין", "אֶת", "הָרְעָפִים", "לִצְלוֹת", "עֲלֵיהוֹן.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "מְלַבְּנִין.", "[וְאִית", "תַּנָּיֵי", "תַנֵּי.", "אֵין", "מְלַבְּנִין.]", "אָמַר", "רַב", "חִסְדָּא.", "מָאן", "דְּאָמַר.", "מְלַבְּנִין.", "בִּבְדוּקִים.", "וּמָאן", "דְּאָמַר.", "אֵין", "מְלַבְּנִין.", "בְּשֶׁאֵינָן", "בְּדוּקִים."]

abbrev applies (permits tested : Bool) := permits == tested

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 17).take 2 = ["רַב", "חִסְדָּא."]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 16).take 7 = ["אָמַר", "רַב", "חִסְדָּא.", "מָאן", "דְּאָמַר.", "מְלַבְּנִין.", "בִּבְדוּקִים."]) ∧
    (applies true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 23).take 6 = ["וּמָאן", "דְּאָמַר.", "אֵין", "מְלַבְּנִין.", "בְּשֶׁאֵינָן", "בְּדוּקִים."]) ∧
    (applies true t ≠ applies false t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.HisdaOnPreviouslyTestedTiles
