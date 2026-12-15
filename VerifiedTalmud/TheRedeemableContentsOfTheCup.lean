import VerifiedTalmud.Catalog
/-! 5:1:2. Read the rhetorical question as ruling out redemption of contents sanctified by the vessel. Use the implication in only the direction stated by the argument. -/
namespace Talmud.TheRedeemableContentsOfTheCup
open Catalog

def words : List String := ["הלכה:", "הוֹצִיאוּ", "לוֹ", "אֶת", "הַכַּף", "כול׳.", "וְלא", "כְבָר", "תַּנִּינתָהּ.", "נָטַל", "אֶת", "הַמַּחְתָּה", "וְעָלָה", "לְרֹאשׁ", "הַמִּזְבֵּחַ.", "כֵּינִי", "מַתְנִיתָה.", "אֶת", "הַכַּף", "וְאֶת", "הַבָּזִךְ.", "מָהוּ", "כַף.", "מָגִיס.", "אָמַר", "רִבִּי", "יוֹסֵה.", "הָדָא", "אָמְרָה.", "כְּלִי", "חוֹל", "הוּא.", "אִין", "תֵּימַר.", "כְּלִי", "קוֹדֶשׁ.", "דָּבָר", "שֶׁקָּדַשׁ", "בְּכֶלִי", "נִפְדֶּה."]

abbrev consistent (sacred redeemable : Bool) := sacred = true → redeemable = false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 24).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵה."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 27).take 5 = ["הָדָא", "אָמְרָה.", "כְּלִי", "חוֹל", "הוּא."] ∧
     (words.drop 36).take 4 = ["דָּבָר", "שֶׁקָּדַשׁ", "בְּכֶלִי", "נִפְדֶּה."]) ∧
    (consistent s true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 32).take 8 = ["אִין", "תֵּימַר.", "כְּלִי", "קוֹדֶשׁ.", "דָּבָר", "שֶׁקָּדַשׁ", "בְּכֶלִי", "נִפְדֶּה."]) ∧
    (consistent s false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheRedeemableContentsOfTheCup
