import VerifiedTalmud.Catalog
/-! 17:5:2. The flags mark that the glass is thick and that it is sharp. One ruling speaks of thick glass, the other of sharp. Rebbi Aḥa is the catalog’s rav-aha (also Rebbi Aha). The English adds a “Rebbi Cohen” whom the Hebrew does not have. The flags mark that the act is moving the glass and that it is carrying it out. Some say one ruling concerns moving it and the other carrying it out. -/
namespace Talmud.GlassThickOrSharpOnShabbat
open Catalog

def words : List String := ["הלכה:", "תַּמָּן", "תַּנְּינָן.", "זְכוּכִית", "לִגְרוֹד", "בָּהּ", "רֹאשׁ", "הַכַּרְכִּד.", "וְהָכָא", "הוּא", "אָמַר", "הָכֵן.", "רִבִּי", "אָחָא", "רִבִּי", "מַיְישָׁא", "בְשֵׁם", "רַבָּנִן", "דְּקַיְסָרִי.", "כָּאן", "בְּעָבָה", "כָּאן", "בְּחַדָּה.", "וְאִית", "דְּבָעֵי", "מֵימַר.", "כָּאן", "בִּמְטַלְטֵל.", "כָּאן", "בְּמוֹצִיא."]

abbrev mayUseGlass (thick sharp : Bool) : Bool := thick && !sharp
abbrev allowedAct (moving carryingOut : Bool) : Bool := moving && !carryingOut

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 12).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-meyasha» then decide ((words.drop 14).take 2 = ["רִבִּי", "מַיְישָׁא"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «rabbi-meyasha» = true ∧
     (words.drop 19).take 4 = ["כָּאן", "בְּעָבָה", "כָּאן", "בְּחַדָּה."]) ∧
    (mayUseGlass t s = true ↔ t = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (m c : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «rabbi-meyasha» = true ∧
     (words.drop 26).take 4 = ["כָּאן", "בִּמְטַלְטֵל.", "כָּאן", "בְּמוֹצִיא."]) ∧
    (allowedAct m c = true ↔ m = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.GlassThickOrSharpOnShabbat
