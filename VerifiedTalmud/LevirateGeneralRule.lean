import VerifiedTalmud.Catalog
/-! 2:3:1. The flag says whether incestuous. Either. -/
namespace Talmud.LevirateGeneralRule
open Catalog

def words : List String := ["משנה:", "כְּלָל", "אָמְרוּ", "בַּיְבָמָה", "כָּל", "שֶׁהִיא", "אֲסוּרָה", "אִיסּוּר", "עֶרְוָה", "לֹא", "חוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת.", "אִיסּוּרָהּ", "אִיסּוּר", "מִצְוָה", "וְאִיסּוּר", "קְדוּשָּׁה", "חוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת.", "אֲחוֹתָהּ", "שֶׁהִיא", "יְבִמְתָּהּ", "אוֹ", "חוֹלֶצֶת", "אוֹ", "מִתְיַיבֶּמֶת."]

abbrev yibum3915 (incest : Bool) : Bool := !incest

theorem textualCase  :
    ((words.drop 4).take 9 = ["כָּל", "שֶׁהִיא", "אֲסוּרָה", "אִיסּוּר", "עֶרְוָה", "לֹא", "חוֹלֶצֶת", "וְלֹא", "מִתְיַיבֶּמֶת."]) ∧
    (yibum3915 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 7 = ["אֲחוֹתָהּ", "שֶׁהִיא", "יְבִמְתָּהּ", "אוֹ", "חוֹלֶצֶת", "אוֹ", "מִתְיַיבֶּמֶת."]) ∧
    (yibum3915 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevirateGeneralRule
