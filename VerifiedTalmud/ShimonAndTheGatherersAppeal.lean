import VerifiedTalmud.Catalog
/-! 9:1:12. The gatherer appeals to Rabbi Shimon’s permission. The reply raises his colleagues’ dissent. Acceptance by the cited authority alone differs from uncontested permission precisely when he permits and someone objects. No function of the individual permission alone can tell whether the opinion is uncontested across all configurations of dissent. This distinguishes the two questions without inferring a general rule for deciding disputes. -/
namespace Talmud.ShimonAndTheGatherersAppeal
open Catalog

def words : List String := ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי", "הֲוָה", "עֲבַר", "בִּשְׁמִיטְּתָא", "וְחָמָא", "חַד", "מְלַקֵּט", "שְׁבִיעִית.", "אָמַר", "לֵיהּ", "וְלֵית", "אָסוּר", "וְלָאוּ", "סְפִחִין", "אִינּוּן.", "אֲמַר", "לֵיהּ", "וְלָא", "אַתְּ", "הוּא", "מַתִּירָן.", "אֲמַר", "לֵיהּ", "וְאֵין", "חֲבֵירַיי", "חֲלוּקִין", "עָלַי.", "קָרָא", "עָלָיו", "וּפוֹרֵץ", "גָּדֵר", "יִשְּׁכֶנּוּ", "נָחָשׁ", "וְכֵן", "הֲוָות", "לֵיהּ."]

def followsOne (permits : Bool) := permits
def uncontested (permits objects : Bool) := permits && !objects

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 4 = ["וְלָא", "אַתְּ", "הוּא", "מַתִּירָן."] ∧
     (words.drop 26).take 4 = ["וְאֵין", "חֲבֵירַיי", "חֲלוּקִין", "עָלַי."]) ∧
    (followsOne a ≠ uncontested a b ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 5 = ["וְלֵית", "אָסוּר", "וְלָאוּ", "סְפִחִין", "אִינּוּן."] ∧
     (words.drop 26).take 4 = ["וְאֵין", "חֲבֵירַיי", "חֲלוּקִין", "עָלַי."]) ∧
    (¬ ∃ f : Bool → Bool, ∀ a b, f (followsOne a) = uncontested a b) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have k := (h true true).symm.trans (h true false); contradiction

end Talmud.ShimonAndTheGatherersAppeal
