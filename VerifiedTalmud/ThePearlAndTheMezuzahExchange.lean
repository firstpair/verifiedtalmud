import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 1:1:36. Read our holy teacher as Judah the Patriarch. In his reply the recipient must protect Artaban’s pearl. Represent the teacher’s account of the mezuzah protecting the sleeping recipient. Swapping gifts reverses both roles. -/
namespace Talmud.ThePearlAndTheMezuzahExchange
open Catalog

def words : List String := ["אַרְטַבָּן", "שְׁלַח", "לְרַבֵּינוּ", "הַקָּדוֹשׁ", "חַד", "מַרְגְּלִי", "טָבָא", "אַטִימֵיטוֹן.", "אֲמַר", "לֵיהּ", "שְׁלַח", "לִי", "מִילָּה", "דְּטָבָה", "דִכְוָותָהּ.", "שְׁלַח", "לֵיהּ", "חַד", "מְזוּזָה.", "אֲמַר", "לֵיהּ", "מַה", "אֲנָא", "שְׁלָחִית", "לָךְ", "מִילָּה", "דְּלֵית", "לָהּ", "טִימֵי.", "וְאַתְּ", "שְׁלַחְתְּ", "לִי", "מִילָּה", "דְּטָבָא", "חַד", "פוֹלָר.", "אֲמָר", "לֵיהּ", "חֲפָצֶיךָ", "וַחֲפָצַיי", "לֹא", "יִשְׁווּ", "בָהּ.", "וְלֹא", "עוֹד", "אֶלָּא", "דְּאַתְּ", "שְׁלַחְתְּ", "לִי", "מִילָּה", "דַּאֲנָא", "מְנַטַּר", "לָהּ.", "וַאֲנָא", "שְׁלָחִית", "לָךְ", "מִילָּה", "דְּאַתְּ", "דְּמָךְ", "לָךְ", "וְהִיא", "מְנַטְּרָה", "לָךְ", "דִּכְתִיב", "בְּהִתְהֲלֶכְךָ", "תַּנְחֶה", "אוֹתָךְ."]

inductive Party where | object | recipient deriving DecidableEq
abbrev guardian (pearl : Bool) := if pearl then Party.recipient else Party.object
abbrev guarded (pearl : Bool) := if pearl then Party.object else Party.recipient

def inPassage (p : Person) : Bool :=
  if p = «artaban-of-the-pearl» then decide ((words.drop 0).take 1 = ["אַרְטַבָּן"]) else
  if p = «rabi» then decide ((words.drop 2).take 2 = ["לְרַבֵּינוּ", "הַקָּדוֹשׁ"]) else
  false

theorem textualCase  :
    (inPassage «artaban-of-the-pearl» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 46).take 7 = ["דְּאַתְּ", "שְׁלַחְתְּ", "לִי", "מִילָּה", "דַּאֲנָא", "מְנַטַּר", "לָהּ."]) ∧
    (guardian true = .recipient ∧ guarded true = .object) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «artaban-of-the-pearl» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 53).take 10 = ["וַאֲנָא", "שְׁלָחִית", "לָךְ", "מִילָּה", "דְּאַתְּ", "דְּמָךְ", "לָךְ", "וְהִיא", "מְנַטְּרָה", "לָךְ"]) ∧
    (guardian p = guarded (!p) ∧ guardian p ≠ guarded p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThePearlAndTheMezuzahExchange
