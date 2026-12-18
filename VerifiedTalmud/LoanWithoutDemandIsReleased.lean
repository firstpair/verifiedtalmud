import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 10:1:14. The first flag marks the Sabbatical year, the second the condition not to demand payment. Rav rules that the condition does not prevent the release. Rebbi Eleazar’s attribution to Rebbi Jehudah concerns the related baraita of the cow divided on New Year’s Day. Rebbi Eleazar is read as the amora Elazar ben Pedat. Link 0 is Rebbi Abba bar Mamal, link 1 Rav Amram, link 2 Rav Mattanah and link 3 Rav. -/
namespace Talmud.LoanWithoutDemandIsReleased
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "לָעְזָר", "דְּרִבִּי", "יוּדָה", "הִיא", "וְרָאוּי", "לְתוֹבְעוֹ", "בְּרֹאשׁ", "הַשָּׁנָה.", "רִבִּי", "בָּא", "בַּר", "מָמָל", "רַב", "עַמְרָם", "רַב", "מַתָּנָה", "בְשֵׁם", "רַב", "הַמַּלְוֶה", "אֶת", "חֲבֵירוֹ", "עַל", "מְנָת", "שֶׁלֹּא", "לְתוֹבְעוֹ", "שְׁבִיעִית", "מְשַׁמְּטָתוֹ.", "וְהָתַנֵּי", "הַשּׁוֹחֵט", "אֶת", "הַפָּרָה", "וְחִילְּקָהּ", "בְּרֹאשׁ", "הַשָּׁנָה", "וְאָמַר", "רִבִּי", "לָעְזָר", "דְּרִבִּי", "יוּדָה", "הִיא", "וְרָאוּי", "הוּא", "לְתוֹבְעוֹ", "בְּרֹאשׁ", "הַשָּׁנָה.", "כַּיי", "דְּאָמַר", "רִבִּי", "בָּא", "בְשֵׁם", "רִבִּי", "זְעִירָא", "מִכֵּיוָן", "שֶׁהוּא", "רָאוּי", "לְתוֹבְעוֹ", "כְּמִי", "שֶׁהוּא", "רָאוּי", "לְהַאֲמִינוֹ.", "וּמִכֵּיוָן", "שֶׁהוּא", "רָאוּי", "לְהַאֲמִינוֹ", "כְּמִי", "שֶהוּא", "רָאוּי", "לִיתֵּן", "לוֹ", "מָעוֹת.", "וְכָאן", "הוֹאִיל", "וְהוּא", "רָאוּי", "לִיתֵּן", "לוֹ", "וְלֹא", "נָתַן", "נַעֲשֵׂית", "רִאשׁוֹנָה", "מִלְוָה."]

abbrev released (sabbatical noDemandClause : Bool) := sabbatical && (noDemandClause || !noDemandClause)
def chainOf (n : Nat) : Person := if n = 0 then «rebbi-abba-b-rebbi-mamal» else if n = 1 then «rav-amram» else if n = 2 then «rav-matenah» else «rav»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 4 = ["אָמַר", "רִבִּי", "לָעְזָר", "דְּרִבִּי"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 3 = ["דְּרִבִּי", "יוּדָה", "הִיא"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 10).take 4 = ["רִבִּי", "בָּא", "בַּר", "מָמָל"]) else
  if p = «rav-amram» then decide ((words.drop 14).take 3 = ["רַב", "עַמְרָם", "רַב"]) else
  if p = «rav-matenah» then decide ((words.drop 16).take 3 = ["רַב", "מַתָּנָה", "בְשֵׁם"]) else
  if p = «rav» then decide ((words.drop 18).take 3 = ["בְשֵׁם", "רַב", "הַמַּלְוֶה"]) else
  if p = «rav-zera» then decide ((words.drop 51).take 3 = ["בְשֵׁם", "רִבִּי", "זְעִירָא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 48).take 4 = ["דְּאָמַר", "רִבִּי", "בָּא", "בְשֵׁם"]) else
  false

theorem textualCase (c : Bool) :
    (participant «rabbi-abba» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 20).take 9 = ["הַמַּלְוֶה", "אֶת", "חֲבֵירוֹ", "עַל", "מְנָת", "שֶׁלֹּא", "לְתוֹבְעוֹ", "שְׁבִיעִית", "מְשַׁמְּטָתוֹ."]) ∧
    (released true true = true ∧ released true false = true ∧ released false c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (participant «rabbi-abba» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rav-amram» = true ∧
     inPassage «rav-matenah» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 10).take 10 = ["רִבִּי", "בָּא", "בַּר", "מָמָל", "רַב", "עַמְרָם", "רַב", "מַתָּנָה", "בְשֵׁם", "רַב"]) ∧
    (chainOf 0 = «rebbi-abba-b-rebbi-mamal» ∧ chainOf 1 = «rav-amram» ∧ chainOf 2 = «rav-matenah» ∧ chainOf 3 = «rav»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoanWithoutDemandIsReleased
