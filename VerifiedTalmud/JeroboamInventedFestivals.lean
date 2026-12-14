import VerifiedTalmud.Catalog
/-! 1:1:5. The pair is month and day. Jeroboam held it on the fifteenth of the eighth month, a month after the festival in Judah. “Besides” links to “besides the Sabbaths of the Eternal”, so Jeroboam invented Sabbaths as well as holidays: two kinds. -/
namespace Talmud.JeroboamInventedFestivals
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "אַבִּין", "בַּר", "כָּהֲנָא.", "אַף", "שַׁבָּתוֹת", "וְיָמִים", "טוֹבִים", "מָצִינוּ", "שֶׁבָּדָה", "לָהֶם", "יָרָבְעַם", "מִלִּיבּוֹ.", "הָדָא", "הִיא", "דִּכְתִיב", "וַיַּעַשׂ", "יָרָבְעָם", "חָג", "בַּחוֹדֶשׁ", "הַשְּׁמִינִי", "בַּחֲמִשָּׁה", "עָשָׂר", "יוֹם", "לַחוֹדֶשׁ", "כֶּחָג", "אֲשֶׁר", "בִּיהוּדָה", "וַיַּעַל", "עַל", "הַמִּזְבֵּחַ", "כֵּן", "עָשָׂה", "בְּבֵית", "אֵל", "לִזְבּוֹחַ", "בַּחוֹדֶשׁ", "אֲשֶׁר", "בָּדָה", "מִלִּיבּוֹ.", "מלבד", "כְּתִיב.", "כְּמַה", "דְאַתְּ", "אֲמַר", "מִלְּבַד", "שַׁבְּתוֹת", "יְי."]

abbrev festival (byJeroboam : Bool) (day : Nat) : Nat × Nat := (if byJeroboam then 8 else 7, day)
abbrev invented (holidays sabbaths : Bool) : Nat := (if holidays then 1 else 0) + (if sabbaths then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abbin-b-cahana» then decide ((words.drop 0).take 5 = ["אָמַר", "רִבִּי", "אַבִּין", "בַּר", "כָּהֲנָא."]) else
  if p = «yerovam-(son-of-nebat)» then decide ((words.drop 17).take 3 = ["וַיַּעַשׂ", "יָרָבְעָם", "חָג"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-abbin-b-cahana» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 17).take 9 = ["וַיַּעַשׂ", "יָרָבְעָם", "חָג", "בַּחוֹדֶשׁ", "הַשְּׁמִינִי", "בַּחֲמִשָּׁה", "עָשָׂר", "יוֹם", "לַחוֹדֶשׁ"]) ∧
    (festival true 15 = (8, 15) ∧ festival false 15 = (7, 15)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-abbin-b-cahana» = true ∧
     inPassage «yerovam-(son-of-nebat)» = true ∧
     (words.drop 41).take 2 = ["מלבד", "כְּתִיב."]) ∧
    (invented true true = 2 ∧ invented true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JeroboamInventedFestivals
