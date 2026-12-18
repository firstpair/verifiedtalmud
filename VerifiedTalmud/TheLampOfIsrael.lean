import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6:9:11. Rabbi Yona and Rabbi Yosei, taken as Rabbi Yosei bar Zevida, his regular colleague. One woman said the lamp had gone out; the other answered that the lamp of Israel does not go out. -/
namespace Talmud.TheLampOfIsrael
open Catalog

def words : List String := ["רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵה", "סָלְקוֹן", "מְבַקְּרָה", "לְרִבִּי", "אָחָא", "דַהֲוָה", "תָשִׁישׁ.", "אָמְרִין.", "נֵלֵךְ", "בָּתַר", "שְׁמִיעַת", "בַּת", "קוֹל.", "שָׁמְעוּן", "קָלֵיהּ", "דְּאִיתְּתָא", "אָמְרָה", "לַחֲבֵירָתָהּ.", "אִיטְפֵּי", "בּוֹצִינָה.", "אָמְרָה", "לָהּ.", "לָא", "יִתְטָּפֵי", "וְלָא", "מִיטְפֵּי", "בוֹצִינֵיהוֹן", "דְּיִשְׂרָאֵל."]

abbrev goodOmen (lampSaidOut denied : Bool) : Bool := !lampSaidOut || denied

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 0).take 4 = ["רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 2).take 3 = ["וְרִבִּי", "יוֹסֵה", "סָלְקוֹן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 6).take 2 = ["לְרִבִּי", "אָחָא"]) else
  false

theorem textualCase (a b : Nat) :
    (participant «rav-aha» = true) ∧
    ((inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 0).take 8 = ["רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵה", "סָלְקוֹן", "מְבַקְּרָה", "לְרִבִּי", "אָחָא"]) ∧
    (a = 1 → b = 1 → a + b = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (participant «rav-aha» = true) ∧
    ((inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 21).take 2 = ["אִיטְפֵּי", "בּוֹצִינָה."] ∧
     (words.drop 25).take 6 = ["לָא", "יִתְטָּפֵי", "וְלָא", "מִיטְפֵּי", "בוֹצִינֵיהוֹן", "דְּיִשְׂרָאֵל."]) ∧
    (goodOmen true true = true ∧ goodOmen true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheLampOfIsrael
