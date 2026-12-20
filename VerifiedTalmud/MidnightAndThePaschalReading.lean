import VerifiedTalmud.Catalog
/-! 1:1:37, 1:1:38. Model the analogy between the two mentions of night as a midnight cutoff. Huna objects that impurity of the hands after midnight can motivate omission even for the other view. Thus omission alone need not distinguish them. Use a single time scale and measure a delay from the announced deadline. Assume dawn is the operative boundary for the class here, leaving the preceding Paschal dispute separate. The protection is limited to a delay smaller than the remaining interval. -/
namespace Talmud.MidnightAndThePaschalReading
open Catalog

def paragraph37 : List String := ["אֲנָן", "תַּנִּינָן", "אֲכִילַת", "פְּסָחִים.", "אִית", "דְּלָא", "תַנֵי", "אֲכִילַת", "פְּסָחִים.", "מַאן", "תַּנָּא", "אֲכִילַת", "פְּסָחִים", "רַבָּנָן.", "וּמַאן", "דְּלָא", "תַנֵי", "אֲכִילַת", "פְּסָחִים", "רִבִּי", "אֱלִיעֶזֶר.", "וּמַאִי", "טַעֲמָא", "דְרִבִּי", "אֱלִיעֶזֶר", "נֶאֱמַר", "כַּאן", "לַיְלָה", "וְנֶאֱמַר", "לְהַלָּן", "לַיְלָה.", "מַה", "לַיְלָה", "שֶׁנֶּאֱמַר", "לְהַלָּן", "חֲצוֹת.", "אַף", "כַּאן", "חֲצוֹת.", "אָמַר", "רִבִּי", "חוּנָה", "וְלֵית", "כַּן", "אֲכִילַת", "פְּסָחִים", "אֲפִילוּ", "כְרַבָּנָן", "דְּתַנִּינָן", "הַפֶּסַח", "אַחַר", "חֲצוֹת", "מְטַמֵּא", "אֶת", "הַיָּדַיִם."]
def paragraph38 : List String := ["כָּל", "הַנֶּאֱכָלִין", "לְיוֹם", "אֶחָד", "קָדְשֵׁי", "[קָדָשִׁים].", "וְאִם", "כֵּן", "לָמָּה", "אָמְרוּ", "חֲכָמִים", "וכו׳", "אִם", "אַתְּ", "הוּא", "אוֹמֵר", "עַד", "שֶׁיַּעֲלֶה", "עֲמוּד", "הַשַּׁחַר", "הוּא", "סָבוּר", "שֶׁלֹּא", "עָלָה", "עֲמוּד", "הַשַּׁחַר.", "נִמְצָא", "אוֹכֵל", "וּמִתְחַיֵּיב.", "מִתּוֹךְ", "שֶׁאַתְּ", "אוֹמֵר", "לוֹ", "עַד", "חֲצוֹת.", "אֲפִילוּ", "הוּא", "אוֹכֵל", "אַחַר", "חֲצוֹת", "אֵינוֹ", "מִתְחַיֵּיב."]
def words : List String := paragraph37 ++ paragraph38

def listed (midnightBinding handObjection : Bool) :=
  !midnightBinding && !handObjection
def exposed (announced lateBy dawn : Nat) := dawn ≤ announced + lateBy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 4 = ["אֲכִילַת", "פְּסָחִים", "רִבִּי", "אֱלִיעֶזֶר."]) else
  if p = «rebbi-huna» then decide ((words.drop 39).take 3 = ["אָמַר", "רִבִּי", "חוּנָה"]) else
  false

theorem omission (h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rebbi-huna» = true ∧
     (words.drop 4).take 5 = ["אִית", "דְּלָא", "תַנֵי", "אֲכִילַת", "פְּסָחִים."] ∧
     (words.drop 31).take 8 = ["מַה", "לַיְלָה", "שֶׁנֶּאֱמַר", "לְהַלָּן", "חֲצוֹת.", "אַף", "כַּאן", "חֲצוֹת."] ∧
     (words.drop 49).take 6 = ["הַפֶּסַח", "אַחַר", "חֲצוֹת", "מְטַמֵּא", "אֶת", "הַיָּדַיִם."]) ∧
    (listed true h = listed false h ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem earlierInstruction (m d e : Nat) :
    ((words.drop 75).take 6 = ["הוּא", "סָבוּר", "שֶׁלֹּא", "עָלָה", "עֲמוּד", "הַשַּׁחַר."] ∧
     (words.drop 84).take 13 = ["מִתּוֹךְ", "שֶׁאַתְּ", "אוֹמֵר", "לוֹ", "עַד", "חֲצוֹת.", "אֲפִילוּ", "הוּא", "אוֹכֵל", "אַחַר", "חֲצוֹת", "אֵינוֹ", "מִתְחַיֵּיב."]) ∧
    (m < d → (exposed d e d ∧ ¬ exposed m e d ↔ e < d-m)) := by
  refine ⟨by decide, ?_⟩
  unfold exposed
  omega

end Talmud.MidnightAndThePaschalReading
