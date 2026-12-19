import VerifiedTalmud.Catalog
/-! 3:2:1. The flag says whether before kneading. Obligated. -/
namespace Talmud.MixedDoughExempt
open Catalog

def words : List String := ["משנה:", "נִידְמְעָה", "עִיסָּתָהּ", "עַד", "שֶׁלֹּא", "גִילְגְּילָה", "פְּטוּרָה", "שֶׁהַמְּדוּמָע", "פָּטוּר", "וּמִשֶּׁגִּלְגְּלָה", "חַיֶיבֶת.", "נוֹלַד", "לָהּ", "סָפֵק", "טוּמְאָה", "עַד", "שֶׁלֹּא", "גִילְגְּלָה", "תֵּיעָשֶׂה", "בְטוּמְאָה", "וּמִשֶּׁגִּילְגְּלָָה", "תֵּיעָשֶׂה", "בְטָהֳרָה."]

abbrev exempt3901 (beforeKneading : Bool) : Bool := beforeKneading

theorem textualCase  :
    ((words.drop 1).take 6 = ["נִידְמְעָה", "עִיסָּתָהּ", "עַד", "שֶׁלֹּא", "גִילְגְּילָה", "פְּטוּרָה"]) ∧
    (exempt3901 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 2 = ["וּמִשֶּׁגִּלְגְּלָה", "חַיֶיבֶת."]) ∧
    (exempt3901 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MixedDoughExempt
