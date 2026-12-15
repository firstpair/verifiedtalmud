import VerifiedTalmud.Catalog
/-! 5:6:3. The first flag marks approaching from above, the second a pit rather than a height. Rabbi Mana’s question shows that one coming from above sees it. It concerns one coming from below, who does not see a pit. -/
namespace Talmud.DepthLikeHeight
open Catalog

def words : List String := ["רִבִּי", "מָנָא", "בָּעֵי.", "מָהוּ", "שֶׁיֵּעָשֶׂה", "אֶת", "הָעוֹמֶק", "כְּגוֹבָה.", "וְהֵיכִי", "דָמֵי.", "אִין", "בַּהוּא", "דַאֲתֵי", "מִן", "עֵיל", "חֲמֵי", "לֵיהּ.", "אֶלָּא", "בְּהַהוּא", "דַאֲתֵי", "מִן", "לְרַע."]

abbrev seesIt (fromAbove isDepth : Bool) : Bool := fromAbove || !isDepth

theorem textualCase (d : Bool) :
    ((words.drop 10).take 7 = ["אִין", "בַּהוּא", "דַאֲתֵי", "מִן", "עֵיל", "חֲמֵי", "לֵיהּ."]) ∧
    (seesIt true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 17).take 4 = ["אֶלָּא", "בְּהַהוּא", "דַאֲתֵי", "מִן"]) ∧
    (seesIt false true = false ∧ seesIt false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DepthLikeHeight
