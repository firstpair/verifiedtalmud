import VerifiedTalmud.Catalog
/-! 4:3:1–2. The first flag marks that the lessor is a Gentile, the second that it is the Sabbatical year. In the Sabbatical year only a Gentile’s field may be rented; in other years either. The first flag marks the view that “encouraging” means saying “plough it well, I will rent it after the Sabbatical”, the second a greeting of “may you succeed”. On the other view “may you succeed” is itself the encouragement, so the greeting is only “peace upon you”. The text does not say which Sage held which view, and the bare name Rebbi Ḥiyya is left unnamed because it does not settle which Ḥiyya is meant. -/
namespace Talmud.GreetingGentilesInTheSabbaticalYear
open Catalog

def paragraph1 : List String := ["משנה:", "חוֹכְרִים", "נִירִין", "מִן", "הַגּוֹיִם", "בַּשְּׁבִיעִית", "אֲבָל", "לֹא", "מִיִּשְׂרָאֵל.", "וּמְחַזְּקִין", "יְדֵי", "גּוֹיִם", "בַּשְּׁבִיעִית.", "אֲבָל", "לֹא", "עַל", "יְדֵי", "יִשְׂרָאֵל.", "וְשׁוֹאֲלִין", "בִּשְׁלוֹמָן", "מִפְּנֵי", "דַרְכֵי", "שָׁלוֹם."]
def paragraph2 : List String := ["הלכה:", "חוֹכְרִים", "נִירִין", "כו׳.", "רִבִּי", "חִיָיה", "רִבִּי", "אִימִּי", "חַד", "אָמַר", "חֲרוֹש", "בָּהּ", "טָבוּת", "וַאֲנָא", "נְסִיב", "לָהּ", "מִינָךְ", "בָּתָר", "שְׁמִיטְתָא.", "וָחָרָנָה", "אָמַר", "אַיַּשֵּׁר.", "מָאן", "דְּאָמַר", "חֲרוֹש", "בָּהּ", "טָבָאוּת", "וַאֲנָא", "נֵסַב", "לָהּ", "מִינָךְ", "בָּתָר", "שְׁמִיטְתָא.", "מַהוּ", "שׁוֹאֲלִין", "בִשְׁלוֹמָן", "אַיַּשֵּׁר.", "מָאן", "דְּאָמַר", "אַיַּשֵּׁר", "מַהוּ", "שׁוֹאֲלִין", "בִשְׁלוֹמָן", "בְשָׁלוֹם", "יִשְׂרָאֵל", "שָׁלוֹם", "עֲלֵיכֶם."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayRent (fromGentile sabbatical : Bool) : Bool := !sabbatical || fromGentile
abbrev mayWishSuccess (encourageMeansPloughing wishSuccess : Bool) : Bool := !wishSuccess || encourageMeansPloughing

def inPassage (p : Person) : Bool :=
  if p = «rebbi-immi» then decide ((words.drop 29).take 2 = ["רִבִּי", "אִימִּי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rebbi-immi» = true ∧
     (words.drop 1).take 5 = ["חוֹכְרִים", "נִירִין", "מִן", "הַגּוֹיִם", "בַּשְּׁבִיעִית"]) ∧
    (mayRent g true = g ∧ mayRent g false = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (w : Bool) :
    (inPassage «rebbi-immi» = true ∧
     (words.drop 60).take 9 = ["מָאן", "דְּאָמַר", "אַיַּשֵּׁר", "מַהוּ", "שׁוֹאֲלִין", "בִשְׁלוֹמָן", "בְשָׁלוֹם", "יִשְׂרָאֵל", "שָׁלוֹם"]) ∧
    (mayWishSuccess false true = false ∧ mayWishSuccess true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.GreetingGentilesInTheSabbaticalYear
