import VerifiedTalmud.Catalog
/-! 7:1:4–6. Count four fingers to a handbreadth. Hard ground has the three-finger exception, soft earth and clay retain the ordinary limit. Zero for lead denotes exemption from this depth test alone. For the working space of two visible bases apply the six-handbreadth allowance independently to each. Keep the vineyard classification separate. -/
namespace Talmud.BuriedVineAndVisibleBase
open Catalog

def paragraph4 : List String := ["אֲפִילוּ", "הִבְרִיכָהּ", "בִּדְלַעַת", "אוֹ", "בְסִילוֹן.", "הָדָא", "דְתֵימָר", "בְּסִילוֹן", "שֶׁל", "חֶרֶס", "אֲבָל", "בְּסִילוֹן", "שֶׁל", "אֵבֶר", "אֵינוֹ", "צָרִיךְ", "עַד", "שֶׁיְּהֵא", "שָׁם", "שְׁלֹשָׁה", "טְפָחִים", "עָפָר", "מִלְּמַעֲלָן."]
def paragraph5 : List String := ["הִבְרִיכָהּ", "בְּסֶלַע", "הָדָא", "דְתֵימָר", "בְּהָדֵין", "צַלְמָא", "בְּרַם", "בְּהָדֵין", "רְכִיכָה", "מִתְפַּתְפֵּת", "הוּא."]
def paragraph6 : List String := ["וְהַאי", "כְּשֶׁאֵין", "הָרִאשׁוֹן", "נִרְאֵית", "אֵבָל", "אִם", "הָיָה", "הָרִאשׁוֹן", "נִרְאֶה", "נוֹתֵן", "שִׁשָּׁה", "טְפָחִים", "לְכָאן", "וְשִׁשָּׁה", "טְפָחִים", "לְכָאן.", "תֵּדַע", "לָךְ", "שֶׁהוּא", "כֵן", "דְּתַנִּינָן", "דְּבַתְרָהּ", "הַמַּבְרִיךְ", "שְׁלֹשָׁה", "גְפָנִים", "וְעִיקְּרֵיהֶן", "נִרְאִין", "וְתַנֵּי", "עֲלָהּ", "בְּמַה", "דְבָרִים", "אֲמוּרִים", "לְעִנְיַין", "הַכֶּרֶם", "אֲבָל", "לְעִנְיַין", "עֲבוֹדָה", "נוֹתֵן", "שִׁשָּׁה", "טְפָחִים", "לְכָאן", "וְשִׁשָּׁה", "טְפָחִים", "לְכָאן."]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
def context7s1p1 : List String := ["משנה:", "הַמַּבְרִיךְ", "אֶת", "הַגֶּפֶן", "בָּאָרֶץ", "אִם", "אֵין", "עָפָר", "עַל", "גַּבָּהּ", "שְׁלֹֹֹֹֹֹֹשָׁה", "טְפָחִים", "לֹא", "יָבִיא", "זֶרַע", "עָלֶיהָ", "אֲפִילוּ", "הִבְרִיכָהּ", "בִּדְלַעַת", "אוֹ", "בְסִילוֹן.", "הִבְרִיכָהּ", "בְּסֶלַע", "אַף", "עַל", "פִּי", "שֶׁאֵין", "עָפָר", "עַל", "גַּבָּהּ", "אֶלָּא", "שָׁלֹשׁ", "אֶצְבָּעוֹת", "מוּתָּר", "לְהָבִיא", "זֶרַע", "עָלֶיהָ.", "הָאַרְכּוּבָה", "שֶׁבְּגֶפֶן", "אֵין", "מוֹדְדִין", "אֶלָּא", "מֵעִיקָּר", "הַשֵּׁנִי."]
inductive Cover where
  | lead | clay | hard | soft
  deriving DecidableEq
def minimum : Cover → Nat
  | .lead => 0
  | .hard => 3
  | _ => 12
def clearBoth (a b : Nat) := 6 ≤ a ∧ 6 ≤ b

theorem textualCase (c : Cover) :
    ((words.drop 7).take 9 = ["בְּסִילוֹן", "שֶׁל", "חֶרֶס", "אֲבָל", "בְּסִילוֹן", "שֶׁל", "אֵבֶר", "אֵינוֹ", "צָרִיךְ"] ∧
     (words.drop 27).take 7 = ["בְּהָדֵין", "צַלְמָא", "בְּרַם", "בְּהָדֵין", "רְכִיכָה", "מִתְפַּתְפֵּת", "הוּא."]) ∧
    (((context7s1p1.drop 10).take 6 = ["שְׁלֹֹֹֹֹֹֹשָׁה", "טְפָחִים", "לֹא", "יָבִיא", "זֶרַע", "עָלֶיהָ"] ∧ (context7s1p1.drop 31).take 6 = ["שָׁלֹשׁ", "אֶצְבָּעוֹת", "מוּתָּר", "לְהָבִיא", "זֶרַע", "עָלֶיהָ."]) ∧ (minimum c < 12 ↔ c = .lead ∨ c = .hard)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Nat) :
    ((words.drop 39).take 11 = ["אִם", "הָיָה", "הָרִאשׁוֹן", "נִרְאֶה", "נוֹתֵן", "שִׁשָּׁה", "טְפָחִים", "לְכָאן", "וְשִׁשָּׁה", "טְפָחִים", "לְכָאן."] ∧
     (words.drop 68).take 10 = ["אֲבָל", "לְעִנְיַין", "עֲבוֹדָה", "נוֹתֵן", "שִׁשָּׁה", "טְפָחִים", "לְכָאן", "וְשִׁשָּׁה", "טְפָחִים", "לְכָאן."]) ∧
    (a+b = 12 → (clearBoth a b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  unfold clearBoth
  omega

end Talmud.BuriedVineAndVisibleBase
