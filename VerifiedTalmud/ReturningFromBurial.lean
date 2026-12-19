import VerifiedTalmud.Catalog
/-! 3:2:1–2. The flag says whether there is time. Do not begin. -/
namespace Talmud.ReturningFromBurial
open Catalog

def paragraph1 : List String := ["משנה:", "קָבְרוּ", "אֶת", "הַמֵּת", "וְחָזְרוּ", "אִם", "יְכוֹלִין", "לְהַתְחִיל", "וְלִגְמוֹר", "עַד", "שֶׁלֹּא", "יַגִּיעוּ", "לְשׁוּרָה", "יַתְחִילוּ", "וְאִם", "לָאו", "לֹא", "יַתְחִילוּ.", "הָעוֹמְדִין", "בְּשׁוּרָה", "הַפְּנִימִיִּין", "פְּטוּרִין", "וְהַחִיצוֹנִין", "חַיָיבִין."]
def paragraph2 : List String := ["הלכה:", "תַּנִּי", "אֵין", "מוֹצִיאִין", "אֶת", "הַמֵּת", "סָמוּךְ", "לְקִרְיַת", "שְׁמַע", "אֶלָּא", "אִם", "כֵּן", "הִקְדִּימוּ", "שָׁעָה", "אַחַת.", "אוֹ", "אִם", "אִיחֲרוּ", "שָׁעָה", "אַחַת", "כְּדֵי", "שֶׁיִּקְרְאוּ", "וְיִתְפַּלְלוּ.", "וְהָא", "תַנִּינָן", "קָבְרוּ", "אֶת", "הַמֵּת", "וְחָזְרוּ.", "תִּיפְתָּר", "בְּאִילֵּין", "דַּהֲווּן", "סָבְרִין", "דְּאִית", "בֵּיהּ", "עֹנָה", "וְלֵית", "בֵּיהּ", "עֹנָה."]

def words : List String := paragraph1 ++ paragraph2
abbrev begin4080 (time : Bool) : Bool := time

theorem textualCase  :
    ((words.drop 5).take 9 = ["אִם", "יְכוֹלִין", "לְהַתְחִיל", "וְלִגְמוֹר", "עַד", "שֶׁלֹּא", "יַגִּיעוּ", "לְשׁוּרָה", "יַתְחִילוּ"]) ∧
    (begin4080 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["וְאִם", "לָאו", "לֹא", "יַתְחִילוּ."]) ∧
    (begin4080 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReturningFromBurial
