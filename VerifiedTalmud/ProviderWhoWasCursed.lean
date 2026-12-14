import VerifiedTalmud.Catalog
/-! 8:6:6–7. The first flag marks that the poor were fed, the second that they cursed the provider. When they prayed for him he said there was no great reward. Rebbi Eliezer (ליעזר) is taken to be the Tanna Rabbi Eliezer ben Hyrcanus, Rabbi Akiva’s teacher. The flags are as above. He took counsel at home and was heard accepting it in order to be cursed and insulted, the case of great reward. -/
namespace Talmud.ProviderWhoWasCursed
open Catalog

def paragraph6 : List String := ["רִבִי", "לִיעֶזֶר", "הֲוָה", "פַּרְנָס.", "חַד", "זְמָן", "נְחִית", "לְבֵיתֵיהּ", "אֲמַר", "לוֹן", "מַאי", "עֲבִידְתּוּן", "אֲמַר", "לֵיהּ", "אֲתַא", "חַד", "סִיעָא", "וְאָכְלוּן", "וְשָׁתוּן", "וּצְלוּן", "עֲלָךְ.", "אֲמַר", "לוֹן", "לֵיכָּא", "אֲגָר", "טָב.", "נְחַת", "זְמָן", "תִּינְיָין", "אֲמַר", "לוֹן", "מַאי", "עֲבִידְתּוּן", "אָמְרוּ", "לֵיהּ", "אֲתַא", "חַד", "סִיעָא", "חוֹרִי", "וְאָכְלוּן", "וְשָׁתוּן", "וְאַקְלוּנָךְ.", "אֲמַר", "לוֹן", "כְּדוֹן", "אִיכָּא", "אֲגָר", "טָב."]
def paragraph7 : List String := ["רִבִי", "עֲקִיבָה", "בְּעוּן", "מִמְנִיתֵיהּ", "פַּרְנָס.", "אֲמַר", "לוֹן", "נִמְלָךְ", "גַּו", "בֵּייתֵיהּ", "הָלְכוּן", "בַּתְרֵיהּ", "שָׁמְעוּן", "קָלֵיהּ", "דְּיֵימַר", "עַל", "מְנָת", "מִתְקַּל", "עַל", "מְנָת", "מִבְזָיָיה."]

def words : List String := paragraph6 ++ paragraph7
abbrev greatReward (fedThem cursed : Bool) := fedThem && cursed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 0).take 3 = ["רִבִי", "לִיעֶזֶר", "הֲוָה"]) else
  if p = «rabbi-akiva» then decide ((words.drop 48).take 3 = ["רִבִי", "עֲקִיבָה", "בְּעוּן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 21).take 5 = ["אֲמַר", "לוֹן", "לֵיכָּא", "אֲגָר", "טָב."]) ∧
    (greatReward true false = false ∧ greatReward false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 63).take 6 = ["עַל", "מְנָת", "מִתְקַּל", "עַל", "מְנָת", "מִבְזָיָיה."]) ∧
    (greatReward true true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ProviderWhoWasCursed
