import VerifiedTalmud.Catalog
/-! 9:4:4. Rabbi Ḥaggai gave the oil out flask by flask. The flag marks a place rented to the claimant. The exchange between Rabbi Ḥizkiya and Rabbi Yirmeya is terse and this is one reading of it. -/
namespace Talmud.FlaskByFlaskDistribution
open Catalog

def words : List String := ["רִבִּי", "חַגַּיי", "מַפְלַג", "לָהּ", "צְלוּחִיִין", "צְלוּחִיִין.", "רִבִּי", "אֶלְעָזָר", "מַפְלַג", "לָיהּ", "צְלוּחִיִין", "צְלוּחִיִין.", "רִבִי", "חִזְקִיָּה", "סְלַק", "גַּבֵּי", "רִבִּי", "יִרְמְיָה", "אָמַר", "לֵיהּ", "זָכִיתִי", "בְּהֵן", "אוֹצָרָה.", "אָמַר", "לֵיהּ", "צוֹר", "לִי", "אִילֵּין", "פְּרִיטַיָיא", "גַּבֵּיךְ", "אָמַר", "לֵיהּ", "הֲרֵי", "מְקוֹמָן", "מוּשְׂכָּר", "לִי.", "אָמַר", "לֵיהּ", "לֹא", "כֵן", "אַפַּקְתָּךְ", "חֲזֹר", "וְזָכִיתָה", "בָהּ."]

abbrev holds (placeRented : Bool) := placeRented

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 1).take 1 = ["חַגַּיי"]) else
  if p = «rabbi-hizkiyah» then decide ((words.drop 13).take 1 = ["חִזְקִיָּה"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 17).take 1 = ["יִרְמְיָה"]) else
  false

theorem textualCase (flasks people : Nat) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 6 = ["רִבִּי", "חַגַּיי", "מַפְלַג", "לָהּ", "צְלוּחִיִין", "צְלוּחִיִין."]) ∧
    (flasks = people * 1 → flasks = people) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-hizkiyah» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 32).take 4 = ["הֲרֵי", "מְקוֹמָן", "מוּשְׂכָּר", "לִי."]) ∧
    (holds r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FlaskByFlaskDistribution
