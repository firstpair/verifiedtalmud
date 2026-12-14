import VerifiedTalmud.Catalog
/-! 4:1:3. The flags mark dough of one owner and of one kind. Only dough of the same kind combines. The first flag marks dough made to be divided while still dough, the second a combined quantity large enough to owe the offering. Such dough is exempt. -/
namespace Talmud.ConnectionForDoughOffering
open Catalog

def words : List String := ["יֵשׁ", "דְּבָרִים", "שֶׁהֵן", "חִיבּוּר", "בַּחַלָּה", "וְאֵינָן", "חִיבּוּר", "בִּטְבוּל", "יוֹם.", "חִיבּוּר", "בִּטְבוּל", "יוֹם", "וְאֵינָן", "חִיבּוּר", "בְּחַלָּה.", "חִיבּוּר", "בְּחַלָּה", "דְּתַנִּינָן", "בִּזְמָן", "שֶׁהֵן", "שֶׁלְאִשָּׁה", "אַחַת", "מִין", "בְּמִינוֹ", "חַיָיב", "וּשְׁלֹא", "בְמִינוֹ", "פָּטוּר.", "וְאֵין", "חִיבּוּר", "בִּטְבוּל", "יוֹם", "דְּתַנִּינָן", "תַּמָּן", "הַמְּכַנִּיס", "חַלּוֹת", "עַל", "מְנָת", "לְהַפְרִישׁ", "וְנָשְׁכוּ", "בֵּית", "שַׁמַּי", "אוֹמְרִים", "חִיבּוּר", "בִּטְבוּל", "יוֹם.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "אֵינָן", "חִיבּוּר.", "בִּטְבוּל", "יוֹם", "דְּתַנִּינָן", "תַּמָּן", "בָּשָׂר", "הַקֹּדֶּשׁ", "שֶׁקָּרַם", "עָלָיו", "הַקּוּפָה.", "הָא", "שְׁאָר", "כָּל", "הַקּוּפָה", "חִיבּוּר", "וְאֵין", "סוֹפוֹ", "לְחֹתְכוֹ.", "וְאֵינָן", "חִיבּוּר", "בְּחַלָּה", "דְּאָמַר", "רִבִּי", "יוֹחָנָן", "הָעוֹשֶׂה", "עִיסָּה", "עַל", "מְנָת", "לְחַלְּקָהּ", "בָּצֵק", "פְטוּרָה", "מִן", "הַחַלָּה."]

abbrev joined (sameOwner sameKind : Bool) := sameOwner && sameKind
abbrev owesChallah (madeToDivide enough : Bool) := enough && !madeToDivide

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 71).take 4 = ["דְּאָמַר", "רִבִּי", "יוֹחָנָן", "הָעוֹשֶׂה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 5 = ["מִין", "בְּמִינוֹ", "חַיָיב", "וּשְׁלֹא", "בְמִינוֹ"]) ∧
    (joined o false = false ∧ joined true true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 74).take 8 = ["הָעוֹשֶׂה", "עִיסָּה", "עַל", "מְנָת", "לְחַלְּקָהּ", "בָּצֵק", "פְטוּרָה", "מִן"]) ∧
    (owesChallah true s = false ∧ owesChallah false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ConnectionForDoughOffering
