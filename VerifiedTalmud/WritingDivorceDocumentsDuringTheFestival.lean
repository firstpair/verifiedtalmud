import VerifiedTalmud.Catalog
/-! 3:3:1–2. For the marriage instruments and receipts set divorce to false. Test only this objection to a listed permission. Represent a prior decision as defeating this particular objection. An outstanding objection does not itself establish prohibition. -/
namespace Talmud.WritingDivorceDocumentsDuringTheFestival
open Catalog

def paragraph1 : List String := ["משנה:", "וָאֵילּוּ", "כּוֹתְבִין", "בַּמּוֹעֵד", "קִידּוּשֵׁי", "נָשִׁים", "גִּיטִּין", "וְשׁוֹבָרִין", "דְּיַיתִּיקִי", "מַתָּנָה", "וּפְרוֹזְבּוּלִין", "אִיגְּרוֹת", "שׁוּם", "וְאִיגְּרוֹת", "מָזוֹן", "שְׁטָרֵי", "חֲלִיצָה", "וּמֵיאוּנִין", "וּשְׁטָרֵי", "בֵרוּרִין", "וּגְזֵירוֹת", "בֵּית", "דִּין", "וְאִיגְּרוֹת", "שֶׁל", "רְשׁוּת:"]
def paragraph2 : List String := ["הלכה:", "וְאֵינוֹ", "מֵיצַר.", "אָמַר", "רִבִּי", "זְעוּרָה.", "מִכֵּיוָן", "שֶׁנָּתַן", "דַּעְתּוֹ", "לְגָרֵשׁ", "אֵינוֹ", "מֵיצַר."]

def words : List String := paragraph1 ++ paragraph2
abbrev sorrowObjection (divorce decided : Bool) := divorce && !decided
abbrev uncontested (listed divorce decided : Bool) := listed && !sorrowObjection divorce decided

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 30).take 2 = ["רִבִּי", "זְעוּרָה."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 1).take 7 = ["וָאֵילּוּ", "כּוֹתְבִין", "בַּמּוֹעֵד", "קִידּוּשֵׁי", "נָשִׁים", "גִּיטִּין", "וְשׁוֹבָרִין"]) ∧
    (uncontested true false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 29).take 9 = ["אָמַר", "רִבִּי", "זְעוּרָה.", "מִכֵּיוָן", "שֶׁנָּתַן", "דַּעְתּוֹ", "לְגָרֵשׁ", "אֵינוֹ", "מֵיצַר."]) ∧
    (uncontested true true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WritingDivorceDocumentsDuringTheFestival
