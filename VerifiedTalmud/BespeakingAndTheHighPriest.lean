import VerifiedTalmud.Catalog
/-! 6:4:8–9. The first flag marks a bespeaking; the second selects the view of Rebbi Eleazar ben Arakh. Others named there agree that it does not. The first flag marks a High Priest; the second marks levirate marriage. He performs ḥaliṣah only, which supports the view that ḥaliṣah frees rather than acquires. -/
namespace Talmud.BespeakingAndTheHighPriest
open Catalog

def paragraph8 : List String := ["אַף", "בֵּית", "שַׁמַּי", "מוֹדֶה", "בָהּ.", "וְאַף", "רִבִּי", "שִׁמְעוֹן", "מוֹדֶה", "בָהּ.", "וְלֹא", "כְרִבִּי", "לָעְזָר", "בֶּן", "עֲרָךְ.", "דְּרִבִּי", "לָעְזָר", "בֶּן", "עֲרָךְ", "אוֹמֵר.", "הַמַּאֲמָר", "קוֹנֶה", "קִנְיָין", "גָּמוּר", "בִּיבָמָה."]
def paragraph9 : List String := ["כֹּהֵן", "גָּדוֹל", "שֶׁמֵּת", "אָחִיו", "חוֹלֵץ", "וְלֹא", "מְיַיבֵּם.", "הָדָא", "מְסַיְיעָא", "לְמָאן", "דְּאָמַר.", "חֲלִיצָה", "פְטוֹר.", "בְּרַם", "כְּמָאן", "דְּמַר", "חֲלִיצָה", "קִנְיָין.", "אוֹמְרִים", "לוֹ.", "עֲבוֹר", "עַל", "דִּבְרֵי", "תוֹרָה."]

def words : List String := paragraph8 ++ paragraph9
abbrev fullAcquisition (maamar arakhView : Bool) : Bool := maamar && arakhView
abbrev performs (highPriest yibum : Bool) : Bool := !(highPriest && yibum)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-arakh» then decide ((words.drop 16).take 4 = ["לָעְזָר", "בֶּן", "עֲרָךְ", "אוֹמֵר."]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-elazar-b-arakh» = true ∧
     (words.drop 20).take 5 = ["הַמַּאֲמָר", "קוֹנֶה", "קִנְיָין", "גָּמוּר", "בִּיבָמָה."]) ∧
    (fullAcquisition true a = a ∧ fullAcquisition false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-arakh» = true ∧
     (words.drop 25).take 7 = ["כֹּהֵן", "גָּדוֹל", "שֶׁמֵּת", "אָחִיו", "חוֹלֵץ", "וְלֹא", "מְיַיבֵּם."]) ∧
    (performs true false = true ∧ performs true true = false ∧ performs false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BespeakingAndTheHighPriest
