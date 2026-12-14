import VerifiedTalmud.Catalog
/-! 3:5:2. Both tannaim are said to state one principle. The paragraph reasons that Rabbi Yose would agree with Rabban Shimon ben Gamliel, but not the reverse, because a fellow does not send out untithed produce. -/
namespace Talmud.CheatsAndTheTwoTannaim
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "יוֹסֵי", "וְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "שְׁנֵיהֶן", "אָמְרוּ", "דָּבָר", "אֶחָד.", "כְּמָה", "דְּרִבִּי", "יוֹסֵי", "אָמַר", "אֵין", "אָנוּ", "אַחֲרָאִין", "לְרַמָּאִין", "כֵּן", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אָמַר", "אֵין", "אָנוּ", "אַחֲרָאִין", "לְרַמָּאִין.", "מִסְתַּבְּרָא", "רִבִּי", "יוֹסֵי", "יוֹדֵי", "לְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "וְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "לֹא", "יוֹדֵי", "לְרִבִּי", "יוֹסֵי.", "רִבִּי", "יוֹסֵי", "יוֹדֵי", "לְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "שֶׁאֵין", "אָנוּ", "אַחֲרָאִין", "לְרַמָּאִין.", "וְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "לֹא", "יוֹדֵי", "לְרִבִּי", "יוֹסֵי.", "שֶׁאֵין", "דֶּרֶךְ", "חָבֵר", "לִהְיוֹת", "מוֹצִיא", "מִבֵּיתוֹ", "דָּבָר", "שֶׁאֵינוֹ", "מְתוּקָּן."]

abbrev notAnswerable (p : Person) : Bool := decide (p = «rabbi-yose-b-chalafta» ∨ p = «rabban-shimon-b-gamliel-(ii)»)
abbrev concedesTo (p q : Person) : Bool := decide (p = «rabbi-yose-b-chalafta» ∧ q = «rabban-shimon-b-gamliel-(ii)»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 4).take 3 = ["שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 7).take 4 = ["שְׁנֵיהֶן", "אָמְרוּ", "דָּבָר", "אֶחָד."]) ∧
    (notAnswerable «rabbi-yose-b-chalafta» = true ∧ notAnswerable «rabban-shimon-b-gamliel-(ii)» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 30).take 7 = ["רִבִּי", "יוֹסֵי", "יוֹדֵי", "לְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) ∧
    (concedesTo «rabbi-yose-b-chalafta» «rabban-shimon-b-gamliel-(ii)» = true ∧ concedesTo «rabban-shimon-b-gamliel-(ii)» «rabbi-yose-b-chalafta» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CheatsAndTheTwoTannaim
