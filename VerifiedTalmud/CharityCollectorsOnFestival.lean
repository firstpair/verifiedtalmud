import VerifiedTalmud.Catalog
/-! 3:1:8. The argument is from the lesser to the greater. Suspicion of feeding others is taken to require suspicion of eating. Take three neighbourhoods with shares a, b and c. The number three is an illustration. -/
namespace Talmud.CharityCollectorsOnFestival
open Catalog

def words : List String := ["גַּבָּאֵי", "צְדָקָה", "בְּיוֹם", "טוֹב", "לֹא", "יְהוּ", "מַכְרִיזִין", "כְּדֶרֶךְ", "שֶׁמַּכְרִיזִין", "בְּחוֹל.", "אֲבָל", "גּוֹבִין", "בְּצִינְעָה", "וְנוֹתְנִין", "לְתוֹךְ", "חֵיקָוֹ", "וּמְחַלְּקִין", "לְכָל", "שְׁכוּנָה", "וּשְׁכוּנָה", "בִּפְנֵי", "עַצְמָהּ.", "גַּבָּאֵי", "קוּפָּה", "בִּשְׁבִיעִית", "לֹא", "יְהוּ", "מְדַקְדְּקִין", "בַּחֲצֵרוֹת", "שֶׁל", "אוֹכְלֵי", "שְׁבִיעִית.", "נָתְנוּ", "לָהֶן", "פַּת", "מוּתָּר", "שֶׁלֹּא", "נֶחְשְׁדוּ", "יִשְׂרָאֵל", "לִהְיוֹת", "נוֹתְנִין", "אֵלָּא", "אוֹ", "מָעוֹת", "אוֹ", "בֵּצוֹת.", "רִבִּי", "חֲנַנְיָה", "בְּשֵׁם", "רִבִּי", "פִינְחָס", "הָדָא", "דְּתֵימַר", "בְּמָקוֹם", "שֶׁזּוֹרְעִין", "וְלֹא", "אוֹכְלִין.", "לֶאֱכֹל", "אֵינָן", "חֲשׁוּדִין", "לֹא", "כָּל", "שֶׁכֵּן", "לְהַאֲכִיל."]

abbrev suspectedOfFeeding (suspectedOfEating : Bool) := suspectedOfEating

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinchas» then decide ((words.drop 50).take 1 = ["פִינְחָס"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-pinchas» = true ∧
     (words.drop 57).take 7 = ["לֶאֱכֹל", "אֵינָן", "חֲשׁוּדִין", "לֹא", "כָּל", "שֶׁכֵּן", "לְהַאֲכִיל."]) ∧
    (suspectedOfFeeding false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (total a b c : Nat) :
    (inPassage «rabbi-pinchas» = true ∧
     (words.drop 16).take 6 = ["וּמְחַלְּקִין", "לְכָל", "שְׁכוּנָה", "וּשְׁכוּנָה", "בִּפְנֵי", "עַצְמָהּ."]) ∧
    (total = a + b + c → total - a = b + c) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CharityCollectorsOnFestival
