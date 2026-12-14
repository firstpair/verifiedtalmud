import VerifiedTalmud.Catalog
/-! 8:3:15. A coin in the mouth, a dish under the bed, bread in the armpit, a knife in a radish and a knife in an etrog: five. Rebbi Ammi is the entry whose Hebrew, רבי אמי, this text uses. The first flag marks sweat coming from a person, the second sweat of the face. All of it is deadly poison except the sweat of the face. -/
namespace Talmud.FiveHazardsAndDeadlySweat
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "אִמִּי", "צְרִיכִין", "לְמֵיחוּשׁ", "לְמָה", "דְבִרְיְיתָא", "חָשְׁשִׁין.", "אָסוּר", "דְלָא", "מִיתַּן", "בַּר", "נַשׁ", "פְּרִיטִין", "גַּו", "פּוּמָא.", "וְתַבְשִילָא", "תוֹתֵי", "עַרְסָא.", "פִּיתָּא", "תְּחוֹת", "שִׁיחִיָּא.", "מִיצַּע", "סַכִּינָא", "גַו", "פּוּגְלָא.", "סַכִּינָא", "גַו", "אֶתְרוֹגָא.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן", "כָּל", "זִיעָא", "דְנַפְקָא", "מִבַּר", "נַשׁ", "סַם", "מָוֶת", "הוּא", "חוּץ", "מִזִּיעַת", "הַפָּנִים."]

abbrev hazards : List String := ["פריטין גו פומא", "תבשילא תותי ערסא", "פיתא תחות שיחיא", "סכינא גו פוגלא", "סכינא גו אתרוגא"]
abbrev deadly (sweat face : Bool) := sweat && !face

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "אִמִּי"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 30).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "בּוּן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 8).take 7 = ["אָסוּר", "דְלָא", "מִיתַּן", "בַּר", "נַשׁ", "פְּרִיטִין", "גַּו"]) ∧
    (hazards.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 40).take 5 = ["סַם", "מָוֶת", "הוּא", "חוּץ", "מִזִּיעַת"]) ∧
    (deadly true f = !f ∧ deadly false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FiveHazardsAndDeadlySweat
