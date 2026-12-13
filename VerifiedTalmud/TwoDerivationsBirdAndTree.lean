import VerifiedTalmud.Catalog
/-! 1:7:5. Holding the bird case fixed, the derivation that counts two for grafting counts one for livestock and conversely. Thus each derivation totals three over the two separate examples. Switching both the textual derivation and the companion act preserves the number. Switching the derivation alone always changes it. -/
namespace Talmud.TwoDerivationsBirdAndTree
open Catalog

def words : List String := ["עַד", "כְּדוֹן", "לֵית", "כְּתִיב", "אֶלָּא", "בְּהֶמְתְּךָ", "לֹא", "תַרְבִּיעַ", "כִּלְאַיִם.", "עוֹף", "מְנַיִין.", "אִית", "תַּנָּיֵי", "תַּנֵּי", "מֵאֶת", "חוּקּוֹתַי", "תִשְׁמוֹרוּ", "וְאִית", "תַּנֵּי", "מִבְּהֶמְתְּךָ", "לֹא", "תַרְבִּיעַ", "כִּלְאַיִם.", "הִרְכִּיב", "אִילָן", "וְהִרְבִּיעַ", "עוֹף", "מָאן", "דַּאֲמַר", "מֵחֻקּוֹתַי", "תִּשְׁמֹרוּ", "חַיָיב", "שְׁתַּיִם.", "מָאן", "דְּאָמַר", "מִבְּהֶמְתְּךָ", "לֹא", "תַרְבִּיעַ", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "כְּשֶׁהִרְבִּיעַ", "בְּהֵמָה", "וְהִרְבִּיעַ", "עוֹף", "מָאן", "דְּאָמַר", "מֵחֻקּוֹתַי", "תִשְׁמוֹרוּ", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "מָאן", "דְּאָמַר", "מִבְּהֶמְתְּךָ", "לֹא", "תַרְבִּיעַ", "כִּלְאַיִם", "חַיָיב", "שְׁתַּיִם."]

def counts (statutes tree : Bool) := if statutes == tree then 2 else 1

theorem textualCase (s : Bool) :
    ((words.drop 23).take 19 = ["הִרְכִּיב", "אִילָן", "וְהִרְבִּיעַ", "עוֹף", "מָאן", "דַּאֲמַר", "מֵחֻקּוֹתַי", "תִּשְׁמֹרוּ", "חַיָיב", "שְׁתַּיִם.", "מָאן", "דְּאָמַר", "מִבְּהֶמְתְּךָ", "לֹא", "תַרְבִּיעַ", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת."] ∧
     (words.drop 42).take 20 = ["כְּשֶׁהִרְבִּיעַ", "בְּהֵמָה", "וְהִרְבִּיעַ", "עוֹף", "מָאן", "דְּאָמַר", "מֵחֻקּוֹתַי", "תִשְׁמוֹרוּ", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "מָאן", "דְּאָמַר", "מִבְּהֶמְתְּךָ", "לֹא", "תַרְבִּיעַ", "כִּלְאַיִם", "חַיָיב", "שְׁתַּיִם."]) ∧
    (counts s true + counts s false = 3 ∧ counts s true ≠ counts s false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s t : Bool) :
    ((words.drop 23).take 4 = ["הִרְכִּיב", "אִילָן", "וְהִרְבִּיעַ", "עוֹף"] ∧
     (words.drop 42).take 4 = ["כְּשֶׁהִרְבִּיעַ", "בְּהֵמָה", "וְהִרְבִּיעַ", "עוֹף"]) ∧
    (counts (!s) (!t) = counts s t ∧ counts (!s) t ≠ counts s t) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

end Talmud.TwoDerivationsBirdAndTree
