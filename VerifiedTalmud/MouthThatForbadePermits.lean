import VerifiedTalmud.Catalog
/-! 2:5:1. The flag says whether witnesses exist. Not believed. -/
namespace Talmud.MouthThatForbadePermits
open Catalog

def words : List String := ["משנה:", "הָאִשָּׁה", "שֶׁאָמְרָה", "אֵשֶׁת", "אִישׁ", "הָיִיתִי", "וּגְרוּשָׁה", "אֲנִי", "נֶאֱמֶנֶת", "שֶׁהַפֶּה", "שֶׁאָסַר", "הוּא", "הַפֶּה", "שֶׁהִתִּיר.", "וְאִם", "יֵשׁ", "עֵדִים", "שֶׁהִיא", "אֵשֶׁת", "אִישׁ", "וְהִיא", "אוֹמֶרֶת", "גְּרוּשָׁה", "אֲנִי", "אֵינָהּ", "נֶאֱמֶנֶת."]

abbrev believed4253 (witnesses : Bool) : Bool := !witnesses

theorem textualCase  :
    ((words.drop 8).take 6 = ["נֶאֱמֶנֶת", "שֶׁהַפֶּה", "שֶׁאָסַר", "הוּא", "הַפֶּה", "שֶׁהִתִּיר."]) ∧
    (believed4253 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 12 = ["וְאִם", "יֵשׁ", "עֵדִים", "שֶׁהִיא", "אֵשֶׁת", "אִישׁ", "וְהִיא", "אוֹמֶרֶת", "גְּרוּשָׁה", "אֲנִי", "אֵינָהּ", "נֶאֱמֶנֶת."]) ∧
    (believed4253 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MouthThatForbadePermits
