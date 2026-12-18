import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:3:16. The first flag marks that he heard the baraita, the second that he had refused at first. Once he heard it he accepted. The three flags mark a sage, a bridegroom and a patriarch. Greatness atones for each of them. -/
namespace Talmud.ZeiraAcceptsOrdination
open Catalog

def words : List String := ["רִבִּי", "זְעִירָא", "הֲווֹן", "בָּעְיָין", "מַמְנִיתֵיהּ", "וְלָא", "בָּעֵי", "מְקַבֵּל", "עֲלוֹי.", "כַּד", "שְׁמַע", "הָהֵן", "תַּנָּיָיא", "תַנֵּי", "חָכָם", "חָתָן", "נָשִׂיא", "גְּדוּלָה", "מְכַפֶּרֶת.", "קְבִיל", "עֲלוֹי", "מַמְנִיתֵיהּ.", "חָכָם.", "מִפְּנֵי", "שֵׂיבָה", "תָּקוּם", "וְהָדַרְתָּ", "פְּנֵי", "זָקֵן.", "מַה", "כְתִיב", "בַּתְרֵיהּ", "וְכִי", "יָגוּר", "אִתְּכֵם", "גֵּר", "בְּאַרְצְכֶם", "לֹא", "תוֹנוּ", "אוֹתוֹ.", "מַה", "הַגֵּר", "מוֹחֲלִין", "לוֹ", "עַל", "כָּל", "עֲווֹנוֹתָיו", "אַף", "חָכָם", "שֶׁנִּתְמַנֶּה", "מוֹחֲלִין", "לוֹ", "עַל", "כָּל", "עֲווֹנוֹתָיו.", "חָתָן.", "וַיֵּלֶךְ", "עֵשָׂיו", "אֶל", "יִשְׁמָעֵאל", "וַיִּקַּח", "אֶת", "מָחֲלַת", "בַּת", "יִשְׁמָעֵאל.", "וְכִי", "מָחֲלַת", "שְׁמָהּ.", "וַהֲלֹא", "בָּשְׂמַת", "שְׁמָהּ.", "אֶלָּא", "שֶׁנִּמְחֲלוּ", "לוֹ", "כָּל", "עֲוֹנוֹתָיו.", "נָשִׂיא.", "בֶּן", "שָׁנָה", "שָׁאוּל", "בְּמָלְכוֹ.", "וְכִי", "בֶּן", "שָׁנָה", "הָיָה.", "אֶלָּא", "שֶׁנִּמְחֲלוּ", "לוֹ", "כָּל", "עֲוֹנוֹתָיו", "כְּתִינּוֹק", "בֶּן", "שָׁנָה."]

abbrev acceptsOrdination (heardBaraita refusedAtFirst : Bool) := heardBaraita || !refusedAtFirst
abbrev greatnessAtones (sage groom patriarch : Bool) := sage || groom || patriarch

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["רִבִּי", "זְעִירָא", "הֲווֹן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «esau» then decide ((words.drop 57).take 1 = ["עֵשָׂיו"]) else
  if p = «ishmael» then decide ((words.drop 58).take 2 = ["אֶל", "יִשְׁמָעֵאל"]) else
  if p = «machalat» then decide ((words.drop 61).take 2 = ["אֶת", "מָחֲלַת"]) else
  if p = «king-saul» then decide ((words.drop 79).take 1 = ["שָׁאוּל"]) else
  false

theorem textualCase (r : Bool) :
    (participant «esau» = true ∧
     participant «ishmael» = true ∧
     participant «machalat» = true ∧
     participant «king-saul» = true) ∧
    ((inPassage «rav-zera» = true ∧
     (words.drop 19).take 3 = ["קְבִיל", "עֲלוֹי", "מַמְנִיתֵיהּ."]) ∧
    (acceptsOrdination true r = true ∧ acceptsOrdination false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g p : Bool) :
    (participant «esau» = true ∧
     participant «ishmael» = true ∧
     participant «machalat» = true ∧
     participant «king-saul» = true) ∧
    ((inPassage «rav-zera» = true ∧
     (words.drop 17).take 2 = ["גְּדוּלָה", "מְכַפֶּרֶת."]) ∧
    (greatnessAtones true g p = true ∧ greatnessAtones false false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases g <;> cases p <;> decide

end Talmud.ZeiraAcceptsOrdination
