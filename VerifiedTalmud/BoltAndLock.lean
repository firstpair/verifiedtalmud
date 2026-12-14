import VerifiedTalmud.Catalog
/-! 10:10:2. As secondary to the lock. The name of the speaker is incomplete in the text. He makes the lock secondary to the bolt. -/
namespace Talmud.BoltAndLock
open Catalog

def words : List String := ["הלכה:", "פיס׳.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּרִבִּי", "[", "]", "כְּדִבְרֵי", "מִי", "שֶׁמַּתִּיר", "עוֹשֶׁה", "הַנֶּגֶר", "טָפֵל", "לַקְּלוֹסְטְרָא.", "כְּדִבְרֵי", "הָאוֹסֵר", "עוֹשֶׁה", "הַקְּלוֹסְטְרָא", "טָפֵל", "לַנֶּגֶר."]

abbrev mayUse (boltSecondary lockSecondary : Bool) : Bool := boltSecondary && !lockSecondary

theorem textualCase  :
    ((words.drop 8).take 7 = ["כְּדִבְרֵי", "מִי", "שֶׁמַּתִּיר", "עוֹשֶׁה", "הַנֶּגֶר", "טָפֵל", "לַקְּלוֹסְטְרָא."]) ∧
    (mayUse true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["כְּדִבְרֵי", "הָאוֹסֵר", "עוֹשֶׁה", "הַקְּלוֹסְטְרָא", "טָפֵל", "לַנֶּגֶר."]) ∧
    (mayUse false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BoltAndLock
