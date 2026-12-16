import VerifiedTalmud.Catalog
/-! 9:1:2–3. The discussion considers permission to marry a relative in each of two cases. The examples give the mother in the first case and daughter in the second without exhausting the relationships. -/
namespace Talmud.ExamplesOfKinInTheCitedMishna
open Catalog

def paragraph2 : List String := ["הלכה:", "אֵילּוּ", "הֵן", "הַנִּשְׂרָפִין", "כול׳.", "תַּמָּן", "תַּנִּינָן."]
def paragraph3 : List String := ["נוֹשְׂאִין", "עַל", "הָאֲנוּסָה", "וְעַל", "הַמְפוּתָּה.", "כֵּינִי", "מַתְנִיתָא.", "נוֹשְׂאִין", "אחד", "הָאֲנוּסָה", "וְאחד", "הַמְפוּתָּה.", "אָנַס", "אִשָּׁה", "מוּתָּר", "בְּאִמָּהּ.", "פִּיתֶּה", "אִשָּׁה", "מוּתָּר", "בְּבִתָּהּ."]

def words : List String := paragraph2 ++ paragraph3
abbrev examples370 := [("rape","mother"),("seduction","daughter")]

theorem textualCase  :
    ((words.drop 5).take 2 = ["תַּמָּן", "תַּנִּינָן."] ∧
     (words.drop 14).take 5 = ["נוֹשְׂאִין", "אחד", "הָאֲנוּסָה", "וְאחד", "הַמְפוּתָּה."]) ∧
    (examples370.map Prod.fst = ["rape","seduction"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 8 = ["אָנַס", "אִשָּׁה", "מוּתָּר", "בְּאִמָּהּ.", "פִּיתֶּה", "אִשָּׁה", "מוּתָּר", "בְּבִתָּהּ."]) ∧
    (examples370.map Prod.snd = ["mother","daughter"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExamplesOfKinInTheCitedMishna
