import VerifiedTalmud.Catalog
/-! 13:5:1–2. Her father, not she, made the pledge. The first flag marks a pledge by the father, the second a pledge she made herself. The Mishnah speaks of a pledge made in her presence; without her presence the Sages agree. The first flag marks her presence, the second Admon’s case. -/
namespace Talmud.FatherPledgedAndTheBridegroomFled
open Catalog

def paragraph1 : List String := ["משנה:", "הַפּוֹסֵק", "מָעוֹת", "לַחֲתָנוֹ", "וּפָשַׁט", "לוֹ", "אֶת", "הָרֶגֶל", "תְּהֵא", "יוֹשֶׁבֶת", "עַד", "שֶׁתַּלְבִּין", "רֹאשָׁהּ.", "אַדְמוֹן", "אוֹמֵר", "אִילּוּ", "אֲנִי", "פָּסַקְתִּי", "לְעַצְמִי", "אֱהֵא", "יוֹשֶׁבֶת", "עַד", "שֶׁתַּלְבִּין", "רֹאשִׁי.", "אַבָּא", "פָסַק", "עָלַי", "מָה", "אֲנִי", "יְכוֹלָה", "לַעֲשׂוֹת", "אוֹ", "כְנוֹס", "אוֹ", "פְטוֹר.", "אָמַר", "רַבָּן", "גַּמְלִיאֵל.", "רוֹאֶה", "אֲנִי", "אֶת", "דִּבְרֵי", "אַדְמוֹן."]
def paragraph2 : List String := ["הלכה:", "הַפּוֹסֵק", "מָעוֹת", "לַחֲתָנוֹ", "וכול׳.", "מַתְנִיתָא", "בְּשֶׁפָּסַק", "בְּמַעֲמָדָהּ.", "אֲבָל", "אִם", "לֹא", "פָסַק", "בְּמַעֲמָדָהּ.", "אַף", "רַבָּנִין", "מוֹדֵיי."]

def words : List String := paragraph1 ++ paragraph2
abbrev admonForcesChoice (fatherPledged ownPledge : Bool) := fatherPledged && !ownPledge
abbrev rabbisAgree (inHerPresence admonCase : Bool) := !inHerPresence && admonCase

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 13).take 2 = ["אַדְמוֹן", "אוֹמֵר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «admon» = true ∧
     (words.drop 24).take 11 = ["אַבָּא", "פָסַק", "עָלַי", "מָה", "אֲנִי", "יְכוֹלָה", "לַעֲשׂוֹת", "אוֹ", "כְנוֹס", "אוֹ", "פְטוֹר."]) ∧
    (admonForcesChoice true o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a : Bool) :
    (inPassage «admon» = true ∧
     (words.drop 51).take 8 = ["אֲבָל", "אִם", "לֹא", "פָסַק", "בְּמַעֲמָדָהּ.", "אַף", "רַבָּנִין", "מוֹדֵיי."]) ∧
    (rabbisAgree false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FatherPledgedAndTheBridegroomFled
