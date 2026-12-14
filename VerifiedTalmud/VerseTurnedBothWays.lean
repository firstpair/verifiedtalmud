import VerifiedTalmud.Catalog
/-! 3:4:10. World 1 is this world and world 2 the world to come. Rabbi Abba bar Kahana answers Rabbi Zeira’s challenge. The reversed reading assigns the halves the other way, and each reading still covers both worlds. -/
namespace Talmud.VerseTurnedBothWays
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "בְּעָא", "קוֹמֵי", "רִבִּי", "זְעִירָא", "הָיְתָה", "נִיטֶּלֶת", "בְּדוקני.", "דֵּלֹמָא", "רִבִּי", "זְעִירָא", "וְרִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא", "וְרִבִּי", "לֵוִי", "הֲווֹן", "יְתִיבִין", "וַהֲוָה", "רִבִּי", "זְעִירָא", "מְקַנְתֵּר", "לְאִילֵּין", "דַּאֲגַדְּתָא", "וְצָוַוח", "לְהוֹן", "סִיפְרֵי", "קִיסְמֵי.", "אֲמַר", "לֵיהּ", "רִבִּי", "בָּא", "בַּר", "כַּהֲנָא", "לָמָּה", "אַתְּ", "מְקַנְתֵּר", "לוֹן", "שְׁאַל", "וְאִינּוּן", "מֵגִיבִין", "לָךְ.", "אֲמַר", "לֵיהּ", "מַהוּ", "הָדֵין", "דִּכְתִיב", "כִּי", "חֲמַת", "אָדָם", "תּוֹדֶךָּ", "שֶׁאֵירִית", "חֵימוֹת", "תַּחְגּוֹר.", "אָמַר", "לֵיהּ", "כִּי", "חֲמַת", "אָדָם", "תּוֹדֶךָּ", "בְּעוֹלָם", "הַזֶּה.", "שֶׁאֵירִית", "חֵימוֹת", "תַּחְגּוֹר", "לְעוֹלָם", "הַבָּא.", "אֲמַר", "לֵיהּ", "אוֹ", "נֵימַר", "כִּי", "חֲמַת", "אָדָם", "תּוֹדֶֶךָּ", "בְּעוֹלָם", "הַבָּא.", "שֶׁאֵירִית", "חֵימוֹת", "תַּחְגּוֹר", "בָּעוֹלָם", "הַזֶּה.", "אָמַר", "רִבִּי", "לֵוִי", "כְּשֶׁתְּעוֹרֵר", "חֲמָתְךָ", "עַל", "הָרְשָׁעִים", "צִדִּיקִים", "רוֹאִין", "מַה", "אַתְּ", "עוֹשֶׂה", "לָהֶן", "וְהֵן", "מוֹדִין", "לְשִׁמְךָ.", "אָמַר", "רִבִּי", "זְעִירָא", "הִיא", "הָפְכָה", "וְהִיא", "מְהַפְּכָה", "לֹא", "שְׁמָעִינָן", "מִינָהּ", "כְּלוּם.", "יִרְמְיָה", "בְנִי", "אֵזֶל", "לְצוֹר", "צוֹר", "דוקניתָךְ", "דְּהִיא", "טָבָא", "מִן", "כְּלוּם."]

abbrev thanksWorld (swap : Bool) : Nat := if swap then 2 else 1
abbrev girdWorld (swap : Bool) : Nat := if swap then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 3 = ["רִבִּי", "יִרְמְיָה", "בְּעָא"]) else
  if p = «rav-zera» then decide ((words.drop 3).take 3 = ["קוֹמֵי", "רִבִּי", "זְעִירָא"]) else
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 12).take 4 = ["וְרִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא"]) else
  if p = «rabbi-levi» then decide ((words.drop 16).take 3 = ["וְרִבִּי", "לֵוִי", "הֲווֹן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 58).take 11 = ["כִּי", "חֲמַת", "אָדָם", "תּוֹדֶךָּ", "בְּעוֹלָם", "הַזֶּה.", "שֶׁאֵירִית", "חֵימוֹת", "תַּחְגּוֹר", "לְעוֹלָם", "הַבָּא."]) ∧
    (thanksWorld false = 1 ∧ girdWorld false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 103).take 8 = ["הִיא", "הָפְכָה", "וְהִיא", "מְהַפְּכָה", "לֹא", "שְׁמָעִינָן", "מִינָהּ", "כְּלוּם."]) ∧
    (thanksWorld s + girdWorld s = 3 ∧ thanksWorld s ≠ girdWorld s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VerseTurnedBothWays
