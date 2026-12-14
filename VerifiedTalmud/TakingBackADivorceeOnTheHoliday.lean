import VerifiedTalmud.Catalog
/-! 1:7:4–5. The first flag marks a divorce after full marriage (false: after preliminary marriage only), the second that it is the holiday. Only a divorcee from full marriage brings no new joy and may be taken back. The first flag marks an item on the baraita’s list, the second that it is the holiday. Rebbi Yudan the father of Rebbi Mattaniah adds only that the baraita uses clean language; Rebbi Mattaniah is mentioned to identify him. -/
namespace Talmud.TakingBackADivorceeOnTheHoliday
open Catalog

def paragraph4 : List String := ["אֲבָל", "מַחֲזִיר", "הוּא", "אֶת", "גְּרוּשָׁתוֹ.", "מִפְּנֵי", "(שֶׁשִּׂמְחָה)", "[שֶׁאֵינָהּ", "שִׂמְחָה]", "הִיא", "לוֹ.", "הָדָא", "דַתְּ", "אֲמַר", "מִן", "הַנִּישּׂוּאִין.", "אֲבָל", "מִן", "הָאֵירוּסִין", "אָסוּר."]
def paragraph5 : List String := ["וְעוֹשָׂה", "אִשָּׁה", "תַּכְשִׁיטֶיהָ", "בַּמּוֹעֵד.", "וְאֵילּוּ", "הֵן", "תַכְשִׁיטֵי", "אִשָּׁה.", "גּוֹדֶלֶת", "וְכוֹחֶלֶת", "וּפוֹקֶסֶת", "וְנוֹטֶלֶת", "אֶת", "שְׂעָרָהּ", "וְאֶת", "צִפָּרְנֶיהָ", "וּמְעֲבֶרְת", "כְּלִי", "חָדָשׁ", "עַל", "פָּנֶיהָ.", "אָמַר", "רִבִּי", "יוּדָן", "אָבוֹי", "דְרִבִּי", "מַתַּנְיָה.", "בְּלָשׁוֹן", "נָקִי", "הִיא", "מַתְנִיתָא."]

def words : List String := paragraph4 ++ paragraph5
abbrev mayTakeBack (afterMarriage onHoliday : Bool) := afterMarriage || !onHoliday
abbrev adornmentAllowed (listed onHoliday : Bool) := listed || !onHoliday

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yudan-the-father-of-rebbi-mattaniah1» then decide ((words.drop 41).take 6 = ["אָמַר", "רִבִּי", "יוּדָן", "אָבוֹי", "דְרִבִּי", "מַתַּנְיָה."]) else
  if p = «rebbi-mattaniah» then decide ((words.drop 44).take 3 = ["אָבוֹי", "דְרִבִּי", "מַתַּנְיָה."]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rebbi-yudan-the-father-of-rebbi-mattaniah1» = true ∧
     inPassage «rebbi-mattaniah» = true ∧
     (words.drop 11).take 9 = ["הָדָא", "דַתְּ", "אֲמַר", "מִן", "הַנִּישּׂוּאִין.", "אֲבָל", "מִן", "הָאֵירוּסִין", "אָסוּר."]) ∧
    (mayTakeBack a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (l : Bool) :
    (inPassage «rebbi-yudan-the-father-of-rebbi-mattaniah1» = true ∧
     inPassage «rebbi-mattaniah» = true ∧
     (words.drop 20).take 8 = ["וְעוֹשָׂה", "אִשָּׁה", "תַּכְשִׁיטֶיהָ", "בַּמּוֹעֵד.", "וְאֵילּוּ", "הֵן", "תַכְשִׁיטֵי", "אִשָּׁה."]) ∧
    (adornmentAllowed l true = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TakingBackADivorceeOnTheHoliday
