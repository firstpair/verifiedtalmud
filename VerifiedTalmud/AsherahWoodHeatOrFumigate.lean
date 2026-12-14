import VerifiedTalmud.Catalog
/-! 3:12:2. The flags mark use of the wood to heat and to fumigate. When the use is determined, one way or the other, all agree: to heat is permitted, to fumigate is forbidden. Rav Ḥasdai, who gives this explanation, has no catalog entry. They disagree only in the indeterminate case, where neither use was specified. -/
namespace Talmud.AsherahWoodHeatOrFumigate
open Catalog

def words : List String := ["הלכה:", "נָטַל", "מִמֶּנָּה", "עֵצִים", "כול׳.", "אָמַר", "רַב", "חַסְדַּאי.", "בִּסְתָם", "חֲלוּקִין.", "מָה", "נָן", "קַיָימִין.", "אִם", "לְהַסִּיק", "דִּבְרֵי", "הַכֹּל", "מוּתָּר.", "אִם", "לְעַשֵּׁן", "דְּבְרֵי", "הַכֹּל", "אָסוּר.", "אֶלָּא", "כֵן", "אֲנָן", "קַיָימִין", "בִּסְתָם."]

abbrev allAgree (toHeat toFumigate : Bool) := toHeat != toFumigate

theorem textualCase (h : Bool) :
    ((words.drop 13).take 5 = ["אִם", "לְהַסִּיק", "דִּבְרֵי", "הַכֹּל", "מוּתָּר."]) ∧
    (allAgree h (!h) = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 23).take 5 = ["אֶלָּא", "כֵן", "אֲנָן", "קַיָימִין", "בִּסְתָם."]) ∧
    (allAgree h h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.AsherahWoodHeatOrFumigate
