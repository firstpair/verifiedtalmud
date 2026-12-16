import VerifiedTalmud.Catalog
/-! 1:1:2. The initial proposal would include varieties of wool alone or linen alone. Either inclusion defeats the concluding distinction. The analogy transfers mutual exclusion from the garment case. This is a necessary distinction, without classifying every pair. -/
namespace Talmud.VarietiesAndKindsInTheGarmentAnalogy
open Catalog

def words : List String := ["הלכה:", "כְּתִיב", "שָׂדְךָ", "לֹא", "תִזְרַע", "כִּלְאַיִם.", "הָיִיתִי", "אוֹמֵר", "אֲפִילוּ", "שְׁנֵי", "מִינֵי", "חִטִּים", "וַאֲפִילוּ", "שְׁנֵי", "מִינֵי", "שְׂעוֹרִים.", "בְּהֶמְתְּךָ", "לֹא", "תַרְבִּיעַ", "כִּלְאַיִם.", "הָיִיתִי", "אוֹמֵר", "אֲפִילוּ", "שׁוֹר", "שָׁחוֹר", "עַל", "גַּבֵּי", "שׁוֹר", "לָבָן", "אוֹ", "שׁוֹר", "לָבָן", "עַל", "גַּבֵּי", "שָׁחוֹר.", "וּבֶגֶד", "כִּלְאַיִם", "שַׁעַטְנֵז", "לֹא", "יַעֲלֶה", "עָלֶיךָ.", "הָיִיתִי", "אוֹמֵר", "שְׁנֵי", "מִינֵי", "צֶמֶר", "וַאֲפִילוּ", "שְׁנֵי", "מִינֵי", "פִּשְׁתִּים.", "פִּירֵשׁ", "בִּבְגָדִים", "לֹא", "תִלְבַּשׁ", "שַׁעַטְנֵז", "צֶמֶר", "וּפִשְׁתִּים", "יַחְדָּיו.", "מַה", "כִלְאֵי", "בְגָדִים", "שֶׁאָסַרְתִי", "לָךְ", "שְׁנֵי", "מִינִין", "לֹא", "זֶה", "מִמִּין", "זֶה", "וְלֹא", "זֶה", "מִמִּין", "זֶה.", "אַף", "כִּלְאַיִם", "שֶׁאָסַרְתִי", "לָךְ", "בְּכָל", "מָקוֹם", "לֹא", "זֶה", "מִמִּין", "זֶה", "וְלֹא", "זֶה", "מִמִּין", "זֶה."]

abbrev distinct386 (aInB bInA : Bool) := !aInB && !bInA

theorem textualCase (b : Bool) :
    ((words.drop 41).take 9 = ["הָיִיתִי", "אוֹמֵר", "שְׁנֵי", "מִינֵי", "צֶמֶר", "וַאֲפִילוּ", "שְׁנֵי", "מִינֵי", "פִּשְׁתִּים."]) ∧
    (distinct386 true b = false ∧ distinct386 b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 73).take 14 = ["אַף", "כִּלְאַיִם", "שֶׁאָסַרְתִי", "לָךְ", "בְּכָל", "מָקוֹם", "לֹא", "זֶה", "מִמִּין", "זֶה", "וְלֹא", "זֶה", "מִמִּין", "זֶה."]) ∧
    (distinct386 a b = distinct386 b a ∧ (distinct386 a b = true ↔ a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.VarietiesAndKindsInTheGarmentAnalogy
