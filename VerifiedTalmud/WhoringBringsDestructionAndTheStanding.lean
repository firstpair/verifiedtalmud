import VerifiedTalmud.Catalog
/-! 1:5:3–4. Wherever one finds whoring, destruction comes to the world: every such place, none without it. The verse has reciting and then shaming; the Mishnah has shaming and then reciting. The answer comes from the double “he makes her stand”. Its speaker (רבי אילי, “Rebbi Hila”) is left unnamed: the spelling is not among the catalog aliases. The flag marks the verse’s order. -/
namespace Talmud.WhoringBringsDestructionAndTheStanding
open Catalog

def paragraph3 : List String := ["וּמְבַזִּין", "עַל", "הַסָּפֵק.", "אָמַר", "רִבִּי", "שִׂמְלַאי.", "בְּכָל", "מָקוֹם", "שֶׁאַתְּ", "מוֹצֵא", "זְנוּת", "אַתְּ", "מוֹצֵא", "אַנְדְּרוֹלְמוֹסִיָּה", "בָּאָה", "בָעוֹלָם."]
def paragraph4 : List String := ["קִרְיָיא", "אָמַר.", "מַקְרִין", "וְאַחַר", "כָּךְ", "מְבַזִּין.", "וּמַתְנִיתָא", "אָמְרָה.", "מְבַזִּין", "וְאַחַר", "כָּךְ", "מַקְרִין.", "אָמַר", "רִבִּי", "אִילַי.", "מִכֵּיוָן", "דִּכְתִיב", "וְהֶעֱמִיד", "וְהֶעֱמִידָהּ", "וְכִי", "יוֹשֶׁבֶת", "הָיְיתָ.", "אֶלָּא", "מַחְמָת", "עֶמְדָּה", "הָרִאשׁוֹנָה", "הָיָה", "פוֹרֵעַ", "אֶת", "רֹאשָׁהּ."]

def words : List String := paragraph3 ++ paragraph4
abbrev order (verseView : Bool) : List String := if verseView then ["recite", "shame"] else ["shame", "recite"]
abbrev destruction (whoring : Bool) (places : Nat) : Nat := if whoring then places else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simlai» then decide ((words.drop 3).take 3 = ["אָמַר", "רִבִּי", "שִׂמְלַאי."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-simlai» = true ∧
     (words.drop 6).take 10 = ["בְּכָל", "מָקוֹם", "שֶׁאַתְּ", "מוֹצֵא", "זְנוּת", "אַתְּ", "מוֹצֵא", "אַנְדְּרוֹלְמוֹסִיָּה", "בָּאָה", "בָעוֹלָם."]) ∧
    (destruction true 4 = 4 ∧ destruction false 4 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-simlai» = true ∧
     (words.drop 18).take 4 = ["מַקְרִין", "וְאַחַר", "כָּךְ", "מְבַזִּין."]) ∧
    (order true = ["recite", "shame"] ∧ order false = ["shame", "recite"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoringBringsDestructionAndTheStanding
