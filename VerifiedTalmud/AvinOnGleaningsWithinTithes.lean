import VerifiedTalmud.Catalog
/-! 7:3:5. The objection invokes the poor person’s claim. The proposed reconciliation needs a further circumstance beyond finding them in the allocation. He reads the permission as concerning gleanings cut with the bunches. This test concerns only the stated use for the tithe contribution elsewhere. -/
namespace Talmud.AvinOnGleaningsWithinTithes
open Catalog

def words : List String := ["בֶּן", "לֵוִי", "שֶׁנִּתְמַנֶּה", "לוֹ", "מַעֲשֵׂר", "טֵבֵל", "וּמָצָא", "בְתוֹכוֹ", "עוֹלֵלוֹת", "הֲרֵי", "זֶה", "עוֹשֶׂה", "אוֹתָן", "תְּרוּמַת", "מַעֲשֵׂר", "בְּמָקוֹם", "אַחֵר.", "וְעוֹלֵלוֹת", "לָאו", "שֶׁל", "עָנִי", "הוּא.", "רִבִּי", "אָבִין", "בְּשֵׁם", "רַבָּנִין", "דְּתַמָּן", "אֲנִי", "אוֹמֵר", "עִם", "הַנִּקְרָצוֹת", "עִם", "הָאֶשְכּוֹלוֹת."]

abbrev proposedUse (inTithe cutTogether : Bool) := inTithe && cutTogether

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 22).take 2 = ["רִבִּי", "אָבִין"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 6).take 3 = ["וּמָצָא", "בְתוֹכוֹ", "עוֹלֵלוֹת"] ∧
     (words.drop 17).take 5 = ["וְעוֹלֵלוֹת", "לָאו", "שֶׁל", "עָנִי", "הוּא."]) ∧
    (proposedUse t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 27).take 6 = ["אֲנִי", "אוֹמֵר", "עִם", "הַנִּקְרָצוֹת", "עִם", "הָאֶשְכּוֹלוֹת."]) ∧
    (proposedUse true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AvinOnGleaningsWithinTithes
