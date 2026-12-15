import VerifiedTalmud.Catalog
/-! 4:2:8. On leaving he gives thanks for his lot. The first flag marks leaving, the second that he gives thanks; on entering the thanks clause does not apply. Rebbi Abun gives the thanks to God who allotted him knowledge and good works: two gifts. -/
namespace Talmud.ThanksForKnowledgeAndGoodWorks
open Catalog

def words : List String := ["וּבִיצִיאָתִי", "אֲנִי", "נוֹתֵן", "הוֹדָיָיה", "עַל", "חֶלְקִי.", "אָמַר", "רִבִּי", "אָבוּן", "לָאֵל", "שֶׁחָלַק", "לִי", "דֵּיעָה", "וּמַעֲשֵׂה", "טוֹב."]

abbrev thanksDue (leaving thanks : Bool) : Bool := !leaving || thanks
abbrev giftsNamed : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 7).take 2 = ["רִבִּי", "אָבוּן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 0).take 5 = ["וּבִיצִיאָתִי", "אֲנִי", "נוֹתֵן", "הוֹדָיָיה", "עַל"]) ∧
    (thanksDue true true = true ∧ thanksDue true false = false ∧ thanksDue false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 9).take 5 = ["לָאֵל", "שֶׁחָלַק", "לִי", "דֵּיעָה", "וּמַעֲשֵׂה"]) ∧
    (giftsNamed = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThanksForKnowledgeAndGoodWorks
