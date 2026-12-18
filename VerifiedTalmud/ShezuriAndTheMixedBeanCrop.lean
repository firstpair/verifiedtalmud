import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 2:5:6–7. The teaching following the ruling for Rabbi Shimon Shezuri distinguishes the time of reaching a third and the time of picking. For the mixed-purpose cases, changing when the beans reach a third changes whether the stated permission for cross-tithing applies. Read the final qualification as governing the preceding case of a late third. In that case picking before or after the boundary determines the model’s year for both products together. -/
namespace Talmud.ShezuriAndTheMixedBeanCrop
open Catalog

def paragraph6 : List String := ["רִבִּי", "בָּא", "בַּר", "זַבְדָּא", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "הֲלָכָה", "כְרִבִּי", "שִׁמְעוֹן", "הַשְּׁזוּרִי.", "אָמַר", "רִבִּי", "יוֹסָה", "הוֹרֵי", "רִבִּי", "לָעְזָר", "לְרִבִּי", "שִׁיבְתַי", "דִצְדוֹקֵי", "כְהָדָא", "דְּרִבִּי", "שִׁמְעוֹן", "שְׁזוּרִי."]
def paragraph7 : List String := ["תַּנֵי", "שֵׁשׁ", "מִידּוֹת", "אָמְרוּ", "חֲכָמִים", "בְּפוּל", "מִצְרִי", "זְרָעוֹ", "לְזֶרַע", "מִתְעַשֵּׂר", "לְשֶׁעָבַר", "זְרָעוֹ", "לְיֶרֶק", "מִתְעַשֵּׂר", "לָבֹא.", "זְרָעוֹ", "לְזֶרַע", "וְיֶרֶק", "אוֹ", "שֶׁזְּרָעוֹ", "לְזֶרַע", "וְחִישֵּׁב", "עָלָיו", "לְיֶרֶק", "מְעַשֵּׂר", "מִזַּרְעוֹ", "עַל", "יַרְקוֹ", "וּמִיַּרְקוֹ", "עַל", "זַרְעוֹ.", "בְּשֶׁהֵבִיא", "שְׁלִישׁ", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "אֲבָל", "אִם", "הֵבִיא", "שְׁלִישׁ", "לְאַחַר", "רֹאשׁ", "הַשָּׁנָה", "זַרְעוֹ", "מִתְעַשֵּׂר", "לְשֶׁעָבַר", "וְיַרְקוֹ", "מִתְעַשֵּׂר", "בִּשְׁעַת", "לְקִיטָתוֹ", "עִישּׂוּרוֹ.", "בְּשֶׁלָּקַט", "מִמֶּנּוּ", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "אֲבָל", "אִם", "לָקַט", "מִמֶּנּוּ", "לְאַחַר", "רֹאשׁ", "הַשָּׁנָה", "בֵּין", "זַרְעוֹ", "בֵּין", "יַרְקוֹ", "מִתְעַשֵּׂר", "לָבֹא."]

def words : List String := paragraph6 ++ paragraph7
def crossTithe (earlyThird mixed : Bool) := earlyThird && mixed
def lateSeedNew (pickedBefore : Bool) := !pickedBefore
def greensNew (pickedBefore : Bool) := !pickedBefore

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 0).take 4 = ["רִבִּי", "בָּא", "בַּר", "זַבְדָּא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 10).take 3 = ["כְרִבִּי", "שִׁמְעוֹן", "הַשְּׁזוּרִי."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 14).take 2 = ["רִבִּי", "יוֹסָה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((paragraph6.drop 17).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rebbi-sabbatai-zadoq» then decide ((paragraph6.drop 19).take 3 = ["לְרִבִּי", "שִׁיבְתַי", "דִצְדוֹקֵי"]) else
  false

theorem textualCase (a : Bool) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rebbi-sabbatai-zadoq» = true) ∧
    ((inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 9).take 4 = ["הֲלָכָה", "כְרִבִּי", "שִׁמְעוֹן", "הַשְּׁזוּרִי."] ∧
     (words.drop 50).take 7 = ["מְעַשֵּׂר", "מִזַּרְעוֹ", "עַל", "יַרְקוֹ", "וּמִיַּרְקוֹ", "עַל", "זַרְעוֹ."] ∧
     (words.drop 57).take 5 = ["בְּשֶׁהֵבִיא", "שְׁלִישׁ", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה"]) ∧
    (crossTithe true a ≠ crossTithe false a ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rebbi-sabbatai-zadoq» = true) ∧
    ((inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 77).take 5 = ["בְּשֶׁלָּקַט", "מִמֶּנּוּ", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה"] ∧
     (words.drop 82).take 13 = ["אֲבָל", "אִם", "לָקַט", "מִמֶּנּוּ", "לְאַחַר", "רֹאשׁ", "הַשָּׁנָה", "בֵּין", "זַרְעוֹ", "בֵּין", "יַרְקוֹ", "מִתְעַשֵּׂר", "לָבֹא."]) ∧
    (lateSeedNew p = greensNew p ∧ (greensNew p = true ↔ p = false))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ShezuriAndTheMixedBeanCrop
