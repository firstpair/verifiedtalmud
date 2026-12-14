import VerifiedTalmud.Catalog
/-! 2:1:18. Three vessels are named, a cup, a bowl and a dish, each rinsed in a different place. Sprinkling the floor directly is taken as forbidden on the Sabbath; that is the background of the saying, not stated in this paragraph. -/
namespace Talmud.CleverWomanOnShabbat
open Catalog

def words : List String := ["רִבִּי", "ירְמְיָה", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "חִיָיה", "בַּר", "אַשִּׁי", "אִשָּׁה", "פִיקָחַת", "מַדִּיחָה", "כּוֹס", "כָּן", "קְעָרָה", "כָן", "תַּמְחוֹי", "כָן.", "נִמְצֵאת", "מַרְבֶּצֶת", "בֵּיתָהּ", "בַַּשַּׁבָּת."]

abbrev floorWetted (places : Nat) (spread : Bool) := spread && decide (3 ≤ places)
abbrev allowed (directSprinkling viaRinsing : Bool) := !directSprinkling && viaRinsing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 2 = ["רִבִּי", "ירְמְיָה"]) else
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 6).take 3 = ["חִיָיה", "בַּר", "אַשִּׁי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 11).take 6 = ["מַדִּיחָה", "כּוֹס", "כָּן", "קְעָרָה", "כָן", "תַּמְחוֹי"]) ∧
    (floorWetted 3 true = true ∧ floorWetted 3 false = false ∧ floorWetted 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     (words.drop 18).take 3 = ["נִמְצֵאת", "מַרְבֶּצֶת", "בֵּיתָהּ"]) ∧
    (allowed d true = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CleverWomanOnShabbat
