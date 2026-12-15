import VerifiedTalmud.Catalog
/-! 7:9:2. The first flag says the hostile woman sent her eruv, the second that the neighbour embraced and kissed the son who brought it. For the sake of peace: the eruv created the occasion for it. The mother learned she was loved and they made peace; without the embrace nothing would have changed. -/
namespace Talmud.EruvOfCourtyardsForPeace
open Catalog

def words : List String := ["הלכה:", "פיּס׳.", "אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "מִפְּנֵי", "מַה", "מְעָרְבִין", "בַּחֲצֵירוֹת.", "מִפְּנֵי", "דַרְכֵי", "שָׁלֹום.", "מַעֲשֶׂה", "בְּאִשָּׁה", "אַחַת", "שֶׁהָיְתָה", "דְבוּבָה", "לַחֲבֵירָתָהּ.", "וְשָׁלְחָת", "עֵירוּבָהּ", "בְּיַד", "בְרָהּ.", "נַסְתֵּיהּ", "וְכָפַפְתֵּיהּ", "וּנְשַׁקְתֵּיהּ.", "אֲתַא", "אֲמַר", "לְאִימֵּיהּ.", "אָמְרָה.", "הָכֵין", "רַחְמָה", "לִי", "וְלָא", "הֲוָות", "יָדְעָה.", "מִתּוֹךְ", "כָּךְ", "עָשׂוּ", "שָׁלוֹם.", "הָדָא", "הוּא", "דִכְתִיב", "דְּרָכֶיהָ", "דַרְכֵי", "נוֹעַם", "וְכָל", "נְתִיבוֹתֶיהָ", "שָׁלוֹם."]

abbrev madePeace (eruvSent childEmbraced : Bool) : Bool := eruvSent && childEmbraced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 2).take 5 = ["אָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 11).take 3 = ["מִפְּנֵי", "דַרְכֵי", "שָׁלֹום."]) ∧
    (madePeace true true = true ∧ madePeace false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 37).take 4 = ["מִתּוֹךְ", "כָּךְ", "עָשׂוּ", "שָׁלוֹם."]) ∧
    (madePeace e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EruvOfCourtyardsForPeace
