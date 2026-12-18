import VerifiedTalmud.Catalog
/-! 7:4:8. A hung guilt offering. Depends on whether he died. -/
namespace Talmud.CertainOrDoubtfulIntercourse
open Catalog

def words : List String := ["בְּעִילָתָהּ", "מָהוּ.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "בְּעִילָתָהּ", "בְּרוּרָה.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "בְּעִילָתָהּ", "סָפֵק.", "מָאן", "דְּאָמַר", "בְּעִילָתָהּ", "בְּרוּרָה.", "מֵבִיא", "אָשָׁם", "תָּלוּי.", "וּמָאן", "דְּאָמַר", "בְּעִילָתָהּ", "סָפֵק.", "מֵת", "פָּטוּר.", "לֹא", "מֵת", "מֵבִיא", "חַטָּאת."]

abbrev offering3138 (certain : Bool) : String := if certain then "hung guilt" else "depends on death"

theorem textualCase  :
    ((words.drop 12).take 7 = ["מָאן", "דְּאָמַר", "בְּעִילָתָהּ", "בְּרוּרָה.", "מֵבִיא", "אָשָׁם", "תָּלוּי."]) ∧
    (offering3138 true = "hung guilt") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 6 = ["וּמָאן", "דְּאָמַר", "בְּעִילָתָהּ", "סָפֵק.", "מֵת", "פָּטוּר."]) ∧
    (offering3138 false = "depends on death") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CertainOrDoubtfulIntercourse
