import VerifiedTalmud.Catalog
/-! 1:11:2. The first flag marks going out to roast at nightfall, the second a careful group. The Jerusalem Talmud’s Rebbi Yose is taken to be rabbi-yose-b-zevida by the project convention. The groups are careful, so they finish roasting in time even when they begin at nightfall. -/
namespace Talmud.PassoverGroupsAreDiligent
open Catalog

def words : List String := ["הלכה:", "מְשַׁלְשְׁלִין", "אֶת", "הַפֶּסַח", "לַתַּנּוּר", "כול׳.", "תַּמָּן", "תַּנִּינָן.", "חָשֵׁיכָה", "יָצְאוּ", "וְצָלוּ", "אֶת", "פִּסְחֵיהֶן.", "וְאַתְּ", "אֲמַר", "הָכֵין.", "אָמַר", "רִבִּי", "יוֹסֵי.", "חֲבוּרוֹת", "זְרִיזוֹת", "הֵן."]

abbrev roastsInTime (atNightfall diligentGroup : Bool) : Bool := !atNightfall || diligentGroup

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 17).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 8).take 4 = ["חָשֵׁיכָה", "יָצְאוּ", "וְצָלוּ", "אֶת"]) ∧
    (roastsInTime true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 19).take 2 = ["חֲבוּרוֹת", "זְרִיזוֹת"]) ∧
    (roastsInTime true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PassoverGroupsAreDiligent
