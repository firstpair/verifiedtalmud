import VerifiedTalmud.Catalog
/-! 9:1:2. Adopt the bracketed negative in the closing case. Separate observation of the killer from the ability to recognize him again. Fix discovery by witnesses. The two possible recognition answers for a killer already seen have the same effect on the declaration. -/
namespace Talmud.SeeingWithoutRecognizingTheKiller
open Catalog

def words : List String := ["הלכה:", "עֶגְלָה", "עֲרוּפָה", "כול׳.", "לֹא", "מִסְתַּבְּרָא", "דְלָא", "וְעָנוּ", "וְאָמְרוּ", "בָּא", "לְהַתְחִיל", "מִתְּחִילַּת", "הַפָּרָשָׁה.", "כִּי", "יִמָּצֵא.", "לֹא", "בְּשָׁעָה", "שֶׁהֵן", "מְצוּיִין.", "כִּי", "יִמָּצֵא.", "לֹא", "שֶׁתְּהֵא", "חוֹזֵר", "וּמְצוֹתֵת", "עָלָיו.", "כִּי", "יִמָּצֵא.", "אֵין", "מְצִיאָה", "בְּכָל", "מָקוֹם", "אֶלָּא", "בְּעֵדִים.", "לֹא", "נוֹדַע", "מִי", "הִכָּהוּ.", "הָא", "אִם", "נוֹדַע", "מִי", "הִכָּהוּ", "אֲפִילוּ", "עֶבֶד", "אֲפִילוּ", "שִׁפְחָה", "לֹא", "הָיוּ", "עוֹרְפִין.", "[תַּמָּן", "אַתְּ", "אָמַר.", "אֲפִילוּ", "עֶבֵד", "אֲפִילוּ", "שִׁפְחָה", "לֹא", "הָיוּ", "עוֹרְפִין]", "וָכָא", "אַתְּ", "אָמַר", "אָכֵין.", "כָּאן", "לָהוֹרֵג", "כָּאן", "לַנֶּהֱרָג.", "וְדָא", "דְאַתְּ", "אָמַר", "אֲפִילוּ", "עֶבֶד", "אֲפִילוּ", "שִׁפְחָה", "לֹא", "הָיוּ", "עוֹרְפִין.", "בְּאוֹתָן", "שֶׁאָמְרוּ.", "אִם", "רוֹאִין", "אָנוּ", "אוֹתוֹ", "מַכִּירִין", "אָנוּ", "אוֹתוֹ.", "אֲבָל", "בְּאוֹתָן", "שֶׁאָמְרוּ.", "אִם", "רוֹאִין", "אָנוּ", "אוֹתוֹ", "אֵין", "אָנוּ", "מַכִּירִין", "אוֹתוֹ.", "[לֹא]", "הָיוּ", "עוֹרְפִין.", "דִּכְתִיב", "וְעֵינֵינוּ", "לֹא", "רָאוּ.", "וַהֲרֵי", "רָאוּ.", "מִכָּל", "מָקוֹם."]

abbrev identified1823 (seen recognize : Bool) := seen && recognize
abbrev unseen1823 (seen : Bool) := !seen

theorem textualCase (s r : Bool) :
    ((words.drop 90).take 11 = ["אִם", "רוֹאִין", "אָנוּ", "אוֹתוֹ", "אֵין", "אָנוּ", "מַכִּירִין", "אוֹתוֹ.", "[לֹא]", "הָיוּ", "עוֹרְפִין."] ∧
     (words.drop 105).take 4 = ["וַהֲרֵי", "רָאוּ.", "מִכָּל", "מָקוֹם."]) ∧
    ((identified1823 s r = false ∧ unseen1823 s = false) ↔ s = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (s r : Bool) :
    ((words.drop 64).take 4 = ["כָּאן", "לָהוֹרֵג", "כָּאן", "לַנֶּהֱרָג."] ∧
     (words.drop 101).take 4 = ["דִּכְתִיב", "וְעֵינֵינוּ", "לֹא", "רָאוּ."]) ∧
    ((unseen1823 s = true ∧ identified1823 s r = false) ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.SeeingWithoutRecognizingTheKiller
