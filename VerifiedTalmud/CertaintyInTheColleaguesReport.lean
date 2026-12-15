import VerifiedTalmud.Catalog
/-! 16:1:3. Use an affirmative finding for certain fulfillment and no finding for doubt. Test only the stated condition. Represent a negative finding separately. The two evidence states fail the same test while remaining distinct. -/
namespace Talmud.CertaintyInTheColleaguesReport
open Catalog

def words : List String := ["חֲבֵרַיָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "טַעֲמוֹן", "דְּרַבָּנִן.", "כִּי", "יֵשְׁבוּ.", "בְּוַדַּאי", "וְלֹא", "בְסָפֵק."]

abbrev established (evidence : Option Bool) := evidence == some true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["חֲבֵרַיָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן."] ∧
     (words.drop 6).take 5 = ["כִּי", "יֵשְׁבוּ.", "בְּוַדַּאי", "וְלֹא", "בְסָפֵק."]) ∧
    (established (some true) = true ∧ established none = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 3 = ["בְּוַדַּאי", "וְלֹא", "בְסָפֵק."]) ∧
    (established none = established (some false) ∧ (none : Option Bool) ≠ some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CertaintyInTheColleaguesReport
