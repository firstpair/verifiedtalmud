import VerifiedTalmud.Catalog
/-! 9:4:2. Three glosses. Socks. -/
namespace Talmud.NamesOfGarments
open Catalog

def words : List String := ["הלכה:", "הַבּוּרְסִין", "בִּרְיָה.", "הַבֻּרְדְּסִין", "דֵּילְמָא.", "הַדַּלְמַטִּיקוֹן", "קוֹלְבִין", "וּמַעֲפוֹרִין", "וּמִנְעֲלוֹת", "הַפִּינוֹן", "דַּרְדְּסִין."]

abbrev glosses2815 : List (String × String) := [("bursin","birri"),("burdesin","delma"),("pinon","socks")]

theorem textualCase  :
    ((words.drop 0).take 5 = ["הלכה:", "הַבּוּרְסִין", "בִּרְיָה.", "הַבֻּרְדְּסִין", "דֵּילְמָא."]) ∧
    (glosses2815.lookup "bursin" = some "birri") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["וּמִנְעֲלוֹת", "הַפִּינוֹן", "דַּרְדְּסִין."]) ∧
    (glosses2815.lookup "pinon" = some "socks") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NamesOfGarments
