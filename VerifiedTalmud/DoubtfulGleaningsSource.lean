import VerifiedTalmud.Catalog
/-! 4:7:6. Record the attribution in this line. Rabbi Shmuel bar Naḥman cites Rabbi Yonatan, who is not modeled because of namesakes. A true flag marks a lawsuit and a false flag the gifts left for the poor. -/
namespace Talmud.DoubtfulGleaningsSource
open Catalog

def words : List String := ["וּמְנַיִין", "שֶׁסָּפֵק", "לֶקֶט", "לֶקֶט.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "יוֹנָתָן", "עָנִי", "וְעָשִׁיר", "הַצְדִיקוּהוּ", "בְּמַתְּנוֹתָיו.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּשֵׁם", "בַּר", "קַפָּרָא", "לֹא", "תַטֶּה", "מִשְׁפַּט", "אֶבְיוֹנְךָ", "בְּרִיבוֹ.", "בְּרִיבוֹ", "אֵין", "אַתְּ", "מַטֵּהוּ.", "אֲבָל", "מַטֵּהוּ", "אַתְּ", "בְּמַתְּנוֹתָיו.", "אָמַר", "רִבִּי", "יוֹחָנָן", "וְכֹה", "זַכָּה", "הוּא", "מַה", "שֶׁשָּׁנָה", "לָנוּ", "רִבִּי", "תַּעֲזוֹב", "הַנַּח", "לִפְנֵיהֶן", "מִשֶׁלָּךְ.", "אָמַר", "רִבִּי", "לָא", "כְּתִיב", "לַגֵּר", "לַיָּתוֹם", "וְלָאַלְמָנָה", "יִהְיֶה", "בֵּין", "מִן", "דִּידָךְ", "בֵּין", "מִדִּידֵיהּ", "הַב", "לֵיהּ."]

abbrev source (p : Person) : Option Person := if p = «rabbi-shimon-b-lakish» then some «bar-kappara» else none
abbrev favored (lawsuit : Bool) := !lawsuit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 5).take 3 = ["שְׁמוּאֵל", "בַּר", "נַחְמָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «bar-kappara» then decide ((words.drop 21).take 1 = ["קַפָּרָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 37).take 1 = ["יוֹחָנָן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 7 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּשֵׁם", "בַּר", "קַפָּרָא"]) ∧
    (source «rabbi-shimon-b-lakish» = some «bar-kappara») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 8 = ["בְּרִיבוֹ", "אֵין", "אַתְּ", "מַטֵּהוּ.", "אֲבָל", "מַטֵּהוּ", "אַתְּ", "בְּמַתְּנוֹתָיו."]) ∧
    (favored l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DoubtfulGleaningsSource
