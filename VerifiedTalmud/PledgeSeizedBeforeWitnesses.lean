import VerifiedTalmud.Catalog
/-! 7:2:2–3. The entry to take a pledge must be attested by witnesses; the second flag marks them. When he was seen throwing pebbles and broken vessels were found there. -/
namespace Talmud.PledgeSeizedBeforeWitnesses
open Catalog

def paragraph2 : List String := ["הלכה:", "הַנִּגְזָל", "כֵּיצַד", "כול׳.", "לְתוֹךְ", "בֵּיתוֹ.", "לֹא", "לְתוֹךְ", "חֲצֵירוֹ.", "לְמַשְׁכְּנוֹ.", "לֹא", "מִשּׁוּם", "דָּבָר", "אַחֵר.", "אָמַר", "רִבִּי", "יִצְחָק.", "וּבִלְבַד", "בָּעֵדִים.", "נִכְנְסוּ", "שְׁנַיִם", "לְמַשׁכְּנוֹ.", "יָיבֹא", "כְהָדָא.", "יָצָא", "חָבוּל", "מִבֵּין", "שְׁנֵיהֶן.", "שְׁנֵיהֶן", "רְאוּיִין", "לְמַשְׁכְּנוּ.", "וּמַה", "חֲמֵי", "לֵיהּ.", "בְּשֶׁרָאוּ", "שְׁנַיִם", "חוֹבְטִין", "עָלָיו", "בְּמַקְלוֹת."]
def paragraph3 : List String := ["רָאוּהוּ", "זוֹרֵק", "צְרוֹרוֹת", "וְנִמְצְאוּ", "שָׁם", "כֵּלִים", "שְׁבוּרִין", "נוֹטֵל", "בְּלֹא", "שְׁבוּעָה."]

def words : List String := paragraph2 ++ paragraph3
abbrev mayClaim (enteredForPledge witnesses : Bool) := enteredForPledge && witnesses
abbrev noOath (sawThrowing foundBroken : Bool) := sawThrowing && foundBroken

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 14).take 3 = ["אָמַר", "רִבִּי", "יִצְחָק."]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 17).take 2 = ["וּבִלְבַד", "בָּעֵדִים."]) ∧
    (mayClaim e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 39).take 10 = ["רָאוּהוּ", "זוֹרֵק", "צְרוֹרוֹת", "וְנִמְצְאוּ", "שָׁם", "כֵּלִים", "שְׁבוּרִין", "נוֹטֵל", "בְּלֹא", "שְׁבוּעָה."]) ∧
    (noOath true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.PledgeSeizedBeforeWitnesses
