import VerifiedTalmud.Catalog
/-! 2:1:4. The flag says whether the lookout reports radiance. It is radiant. -/
namespace Talmud.ItIsRadiant
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "אָמַר", "לָהֶן", "הַמְמוּנֶּה", "צְאוּ", "וּרְאוּ", "אִם", "הִגִּיעַ", "זְמַן", "הַשְּׁחִיטָה.", "אִם", "הִגִּיעַ", "הָרוֹאֶה", "אוֹמֵר", "בּוֹרְקִי.", "מָהוּ", "בּוֹרְקִי.", "בַּרְקַת.", "תַּמָּן", "אָ‍מְרֵי.", "בְּרֹק", "בּוֹרְקָה.", "אַנְהַר", "מַנְהָרָא."]

abbrev slaughter2824 (radiant : Bool) : Bool := radiant

theorem textualCase  :
    ((words.drop 2).take 9 = ["אָמַר", "לָהֶן", "הַמְמוּנֶּה", "צְאוּ", "וּרְאוּ", "אִם", "הִגִּיעַ", "זְמַן", "הַשְּׁחִיטָה."]) ∧
    (slaughter2824 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["אִם", "הִגִּיעַ", "הָרוֹאֶה", "אוֹמֵר", "בּוֹרְקִי."]) ∧
    (slaughter2824 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ItIsRadiant
