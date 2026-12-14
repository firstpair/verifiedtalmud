import VerifiedTalmud.Catalog
/-! 1:1:3–4. Use the count in Rabbi Yehoshua ben Levi’s statement. The flags record a transgression and a resulting profanation. -/
namespace Talmud.TwoMattersOneCourt
open Catalog

def paragraph3 : List String := ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "וַעֲשִׂיתֶם", "לוֹ.", "שְׁנֵי", "דְבָרִים", "מְסוּרִין", "לְבֵית", "דִּין", "אַתְּ", "תּוֹפֵשׂ", "אֶחָד", "מֵהֶן.", "יָצָא", "דָבָר", "שֶׁהוּא", "מָסוּר", "לַשָּׁמַיִם."]
def paragraph4 : List String := ["כָּתוּב", "וְלֹא", "יְחַלֵּל", "זַרְעוֹ", "בְּעַמָּיו.", "אֵין", "לִי", "אֶלָּא", "זֶרַע", "שֶׁהוּא", "מִתְחַלֵּל.", "הִיא", "עַצְמָהּ", "מְנַיִין.", "וְדִין", "הוּא.", "מָה", "אִם", "הַזֶּרַע", "שֶׁלֹּא", "עָבַר", "עֲבֵירָה", "הֲרֵי", "הוּא", "מִתְחַלֵּל.", "הִיא", "שֶׁעָבְרָה", "עֲבֵירָה", "אֵינוֹ", "דִין", "שֶׁתִּתְחַלֵּל.", "הוּא", "עַצְמוֹ", "יוֹכִיחַ.", "שֶׁעָבַר", "עֲבֵירָה", "וְאֵינוֹ", "מִתְחַלֵּל.", "לֹא.", "אִם", "אָמַרְתָּה", "בְאִישׁ", "שֶׁאֵינוֹ", "מִתְחַלֵּל", "בְּכָל", "מָקוֹם", "תֹּאמַר", "בְּאִשָּׁה", "שֶׁהִיא", "מִתְחַלֶּלֶת", "בְּכָל", "מָקוֹם.", "הוֹאִיל", "וְהִיא", "מִתְחַלֶּלֶת", "בְּכָל", "מָקוֹם", "דִּין", "הוּא", "שֶׁתִּתְחַלֵּל.", "וְאִם", "נַפְשָׁךְ", "לוֹמַר.", "לֹא", "יָחוֹל", "וְלֹא", "יְחַלֵּל.", "אַף", "מִי", "שֶׁהָיָה", "כָשֵׁר", "וְנִתְחַלֵּל."]

def words : List String := paragraph3 ++ paragraph4
abbrev refutes (sinned profaned : Bool) := sinned && !profaned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem textualCase (c t : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 7).take 9 = ["שְׁנֵי", "דְבָרִים", "מְסוּרִין", "לְבֵית", "דִּין", "אַתְּ", "תּוֹפֵשׂ", "אֶחָד", "מֵהֶן."]) ∧
    (c = 2 → t = 1 → t < c ∧ c - t = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s p : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 52).take 3 = ["הוּא", "עַצְמוֹ", "יוֹכִיחַ."] ∧
     (words.drop 55).take 4 = ["שֶׁעָבַר", "עֲבֵירָה", "וְאֵינוֹ", "מִתְחַלֵּל."]) ∧
    (refutes s p = true ↔ s = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.TwoMattersOneCourt
