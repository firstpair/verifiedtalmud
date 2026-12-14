import VerifiedTalmud.Catalog
/-! 2:7:3. The first flag marks that the kid was roasted whole, head over its legs and innards; the second that part of it was parboiled or cooked. Only a wholly roasted kid is helmeted. Todos (the catalog’s todos, תודוס; here spelled תוודוס and תוודס) led the Romans to eat helmeted kid-goats on Passover night, which looks like eating sacrifices outside Jerusalem (institutor 1). The Sages wrote that they would have banned anyone else who did so (first flag false); Todos they spared. -/
namespace Talmud.HelmetedKidAndTodosOfRome
open Catalog

def words : List String := ["וְעוֹשִׂין", "גְּדִי", "מְקוּלָּס", "בְּלֵילֵי", "פְסָחִים.", "וַחֲכָמִים", "אוֹסְרִין.", "אֵי", "זֶהוּ", "גְדִי", "מְקוּלָּס.", "כּוּלּוֹ", "צְלִי.", "רֹאשׁוֹ", "עַל", "כְּרָעָיו", "וְעַל", "קִרְבּוֹ.", "שָׁלַק", "מִקְצַת", "וּבִישֵּׁל", "מִקְצַת", "אֵין", "זֶה", "גְדִי", "מְקוּלָּס.", "מַכְנִיסִין", "גְדִי", "מְקוּלָּס", "בְּלֵילֵי", "יוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁלְחַג", "(וּבְיוֹם", "טוֹב", "הָרִאשׁוֹן)", "[וּבְלֵילֵי", "יוֹם", "טוֹב", "הָאַחֲרוֹן]", "שֶׁלְפֶּסַח.", "מַכְנִיסִין", "עֵגֶל", "מְקוּלָּס", "בְּלֵילֵי", "יוֹם", "טוֹב", "הָרִאשׁוֹן", "שֶׁלְפֶּסַח", "אֲבָל", "לֹא", "גְדִי", "מְקוּלָּס.", "תַּנֵּי.", "אָמַר", "רִבִּי", "יסֵה.", "תֵּווּדֵוֹס", "אִישׁ", "רוֹמִי", "הִנְהִיג", "עַל", "אַנְשֵׁי", "רוֹמִי", "שֶׁיְּהוּ", "אוֹכְלִין", "גְּדָיִים", "מְקוּלָּסִין", "בְּלֵילֵי", "פְסָחִים.", "שָׁ‍לְחוּ", "חֲכָמִים", "וְאָמְרוּ", "לוֹ", "אִילוּלֵא", "שֶׁאַתּ", "תֵּווּדַס", "לֹא", "הָיִינוּ", "מְנַדִּין", "אוֹתָךְ.", "מָהוּ", "תֵּווּדַס.", "אָמַר", "רִבִּי", "חֲנַנְיָה.", "דַּהֲוָה", "מְשֵׁלֵּחַ", "פַּרְנָסַתְהוֹן", "דְּרַבָּנִן.", "לֹא", "נִמְצֵאתָ", "מֵבִיא", "אֶת", "הָרַבִּים", "לִידֵי", "אֲכִילַת", "קֳדָשִׁים", "בַּחוץ.", "שֶׁכָּל", "הַמֵּבִיא", "אֶת", "הָרַבִּים", "לִידֵי", "אֲכִילַת", "קֳדָשִׁים", "בַּחוץ", "צָרִיךְ", "נִידּוּי."]

abbrev helmeted (roastedWhole partBoiled : Bool) : Bool := roastedWhole && !partBoiled
abbrev wouldBan (isTodos introducedIt : Bool) : Bool := introducedIt && !isTodos
abbrev institutor (p : Person) : Nat := if p = «todos» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «todos» then decide ((words.drop 58).take 3 = ["תֵּווּדֵוֹס", "אִישׁ", "רוֹמִי"]) else
  false

theorem textualCase (r b : Bool) :
    (inPassage «todos» = true ∧
     (words.drop 18).take 4 = ["שָׁלַק", "מִקְצַת", "וּבִישֵּׁל", "מִקְצַת"]) ∧
    (helmeted r b = true ↔ (r = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases b <;> decide

theorem consequence  :
    (inPassage «todos» = true ∧
     (words.drop 75).take 6 = ["אִילוּלֵא", "שֶׁאַתּ", "תֵּווּדַס", "לֹא", "הָיִינוּ", "מְנַדִּין"]) ∧
    (institutor «todos» = 1 ∧ wouldBan true true = false ∧ wouldBan false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HelmetedKidAndTodosOfRome
