import VerifiedTalmud.Catalog
/-! 5:6:1. Both the workers and the owner must have forgotten it. At 5:6:2 Rabbi Shimon ben Yehuda reports Rabbi Shimon, who also requires passersby to forget it. -/
namespace Talmud.ForgottenByEveryone
open Catalog

def words : List String := ["משנה:", "הָעוֹמֶר", "שֶׁשְּׁכָחוּהוּ", "פוֹעֲלִים", "וְלֹא", "שְׁכָחוֹ", "בַּעַל", "הַבַּיִת", "שְׁכָחוֹ", "בַּעַל", "הַבַּיִת", "וְלֹא", "שְׁכָחוּהוּ", "פוֹעֲלִים", "עָמְדוּ", "הָעֲנִיִים", "בְּפָנָיו", "אוֹ", "שֶׁחִיפּוּהוּ", "בְקַשׁ", "הֲרֵי", "זֶה", "אֵינוֹ", "שִׁכְחָה."]

def context5s6p2 : List String := ["הלכה:", "הָעוֹמֶר", "שֶׁשְּׁכָחוּהוּ", "פוֹעֲלִין", "וְלֹא", "שְׁכָחוֹ", "בַּעַל", "הַבַּיִת", "אֵינוֹ", "שִׁכְחָה", "דִּכְתִיב", "קְצִירְךָ", "וְשָׁכַחְתָּ.", "שְׁכָחוֹ", "בַּעַל", "הַבַּיִת", "וְלֹא", "שְׁכָחוּהוּ", "פוֹעֲלִים", "אֵינוֹ", "שִׁכְחָה", "דִּכְתִיב", "כִּי", "תִקְצוֹר", "וְשָׁכַחְתָּ.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יְהוּדָה", "אוֹמֵר", "מִשֵּׁם", "רִבִּי", "שִׁמְעוֹן", "אֲפִילוּ", "חַמָּרִין", "שֶׁהֵן", "עוֹבְרִין", "בַּדֶּרֶךְ", "וְרָאוּ", "עוֹמֶר", "אֶחָד", "שֶׁשְּׁכָחוּהוּ", "פוֹעֲלִים", "וְלֹא", "שְׁכָחוֹ", "בַּעַל", "הַבַּיִת", "אֵינוֹ", "שִׁכְחָה", "עַד", "שֶׁיִּשְׁכְּחוּהוּ", "כָּל", "אָדָם."]
abbrev forgotten2195 (workers owner : Bool) := workers && owner
abbrev shimon2195 (workers owner passers : Bool) := workers && owner && passers
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((context5s6p2.drop 25).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יְהוּדָה"]) else
  if p = «shimon-bar-yochai» then decide ((context5s6p2.drop 31).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (w o : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 1).take 13 = ["הָעוֹמֶר", "שֶׁשְּׁכָחוּהוּ", "פוֹעֲלִים", "וְלֹא", "שְׁכָחוֹ", "בַּעַל", "הַבַּיִת", "שְׁכָחוֹ", "בַּעַל", "הַבַּיִת", "וְלֹא", "שְׁכָחוּהוּ", "פוֹעֲלִים"]) ∧
    (forgotten2195 w o = true ↔ w = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> decide

theorem consequence (w o p : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 4 = ["הֲרֵי", "זֶה", "אֵינוֹ", "שִׁכְחָה."]) ∧
    (shimon2195 w o p = true → forgotten2195 w o = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases o <;> cases p <;> decide

end Talmud.ForgottenByEveryone
