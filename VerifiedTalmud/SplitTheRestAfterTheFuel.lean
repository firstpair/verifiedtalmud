import VerifiedTalmud.Catalog
/-! 5:2:7. The priest gets the value of the heave as fuel, and the rest of its value is split. Values are in a common unit. The owner of the wheat receives the price of barley, and the difference between wheat and barley is split. -/
namespace Talmud.SplitTheRestAfterTheFuel
open Catalog

def words : List String := ["תַּנֵּי", "סְאָה", "תְרוּמָה", "שֶׁנָּפְלָה", "לְמֵאָה", "אוֹמֵר", "לַכֹּהֵן", "וְלֹא", "דְמֵי", "עֵצִים", "אֲנִי", "חַיָיב", "לָךְ", "טוֹל", "לָךְ", "דְּמֵי", "עֵצֵיךְ.", "וְהוּא", "אוֹמֵר", "לוֹ", "וְכִי", "סְאָה", "תְרוּמָה", "שֶׁנָּפְלָה", "לְפָחוֹת", "מִמֵּאָה", "שֶׁמָּא", "אֵינָה", "מְדַמָּעַת", "אֶת", "הַכְּרִי.", "וְעֵצִים", "מְדַמְּעִין", "אֶת", "הַכְּרִי.", "וְלֹא", "סוֹפָךְ", "מִיתְנִינָהּ", "לְכֹהֵן", "חוֹרָן", "וְהוּא", "נוֹתֵן", "לוֹ", "דְמֵי", "עֵצִים.", "מַאי", "כְדוֹן", "נוֹתֵן", "לוֹ", "דְמֵי", "עֵצִים", "וְהַשְּׁאָר", "יַחֲלוֹקוּ.", "חַד", "בַּר", "נַשׁ", "אַפִּיל", "שְׂעוֹרִין", "גַּו", "חִטִּין.", "אָתָא", "עוּבְדָא", "קוֹמֵי", "רִבִּי", "יוֹדָה", "בַּר", "שָׁלוֹם", "וְאָמַר", "יִתֵּן", "לוֹ", "דְמֵי", "שְׂעוֹרִין.", "וְהַשְּׁאָר", "יַחֲלוֹקוּ."]

abbrev priestShare (total fuel : Nat) : Nat := fuel + (total - fuel) / 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehuda-b-rabbi-shalom» then decide ((words.drop 62).take 5 = ["קוֹמֵי", "רִבִּי", "יוֹדָה", "בַּר", "שָׁלוֹם"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehuda-b-rabbi-shalom» = true ∧
     (words.drop 47).take 6 = ["נוֹתֵן", "לוֹ", "דְמֵי", "עֵצִים", "וְהַשְּׁאָר", "יַחֲלוֹקוּ."]) ∧
    (priestShare 100 10 = 55 ∧ priestShare 10 10 = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehuda-b-rabbi-shalom» = true ∧
     (words.drop 68).take 6 = ["יִתֵּן", "לוֹ", "דְמֵי", "שְׂעוֹרִין.", "וְהַשְּׁאָר", "יַחֲלוֹקוּ."]) ∧
    (priestShare 10 6 = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SplitTheRestAfterTheFuel
