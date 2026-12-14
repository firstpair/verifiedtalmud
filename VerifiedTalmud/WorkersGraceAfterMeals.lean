import VerifiedTalmud.Catalog
/-! 2:5:5–6. The flags record reciting and signalling with the eyes. They say the first and one merged blessing for the land and Jerusalem. Those paid in meals say four; Rabbi Mana infers that work is barred while blessing. -/
namespace Talmud.WorkersGraceAfterMeals
open Catalog

def paragraph5 : List String := ["תַּנִּי", "לֹא", "יְהֵא", "מְרַמֵּז", "בְּעֵינָיו", "וְקוֹרֵא."]
def paragraph6 : List String := ["תַּנִּי", "הַפּוֹעֲלִין", "שֶׁהָיוּ", "עוֹשִׂין", "מְלָאכָה", "אֵצֶל", "בַּעַל", "הַבַּיִת", "הֲרֵי", "אֵילּוּ", "מְבָרְכִין", "בְּרָכָה", "רִאשׁוֹנָה", "וְכוֹלְלִין", "שֶׁל", "יְרוּשָׁלַיִם", "וְשֶׁל", "אָרֶץ", "וְחוֹתְמִין", "בְּשֶׁל", "אָרֶץ.", "אֲבָל", "אִם", "הָיוּ", "עוֹשִׂין", "עִמּוֹ", "בִסְעוּדָן", "אוֹ", "שֶׁהָיָה", "בַעַל", "הַבַּיִת", "אוֹכֵל", "עִמָּהֶן", "הֲרֵי", "אֵילּוּ", "מְבָרְכִין", "אַרְבַּע.", "אָמַר", "רִבִּי", "מָנָא", "זֹאת", "אוֹמֶרֶת", "שֶׁאָסוּר", "לַעֲשׂוֹת", "מְלָאכָה", "בְשָׁעָה", "שֶׁיְבָרֵךְ.", "דִּלָכֵן", "מַה", "אֲנָן", "אָמְרִין", "יַעֲשֶׂה", "מְלָאכָה", "וִיבָרֵךְ."]

def words : List String := paragraph5 ++ paragraph6
abbrev proper (reciting signalling : Bool) := reciting && !signalling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 44).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 1).take 5 = ["לֹא", "יְהֵא", "מְרַמֵּז", "בְּעֵינָיו", "וְקוֹרֵא."]) ∧
    (proper r s = true ↔ r = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (f m a : Nat) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     (words.drop 16).take 11 = ["מְבָרְכִין", "בְּרָכָה", "רִאשׁוֹנָה", "וְכוֹלְלִין", "שֶׁל", "יְרוּשָׁלַיִם", "וְשֶׁל", "אָרֶץ", "וְחוֹתְמִין", "בְּשֶׁל", "אָרֶץ."] ∧
     (words.drop 39).take 4 = ["הֲרֵי", "אֵילּוּ", "מְבָרְכִין", "אַרְבַּע."]) ∧
    (f = 1 → m = 1 → a = 4 → f + m = 2 ∧ a - (f + m) = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WorkersGraceAfterMeals
