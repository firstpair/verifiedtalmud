import VerifiedTalmud.Catalog
/-! 8:4:3. The first flag marks building a house; the second marks rebuilding one that fell. The first flag marks taking a wife; the second marks remarrying one’s divorcee. Rebbi Yose of the Jerusalem Talmud is identified with rabbi-yose-b-zevida by project convention; that identification is assumed. -/
namespace Talmud.WhoReturnsFromTheBattleLine
open Catalog

def words : List String := ["מַה", "תַלְמוּד", "לוֹמַר", "אֲשֶׁר", "בָּנָה.", "פְּרָט", "לְשֶׁנָּפַל", "בֵּיתוֹ", "וּבְנָאוֹ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "זֹאת", "אוֹמֶרֶת.", "הַמַחֲזִיר", "אֶת", "גְּרוּשָׁתוֹ", "לֹא", "הָיָה", "חוֹזֵר.", "יָכוֹל", "הַבּוֹנֶה", "בַיִת", "בְּחוּצָה", "לָאָרֶץ", "יְהֵא", "חוֹזֵר.", "תַּלְמוּד", "לוֹמַר", "וְלֹא", "חֲנָכוֹ.", "אֵת", "שֶׁמִּצְוָה", "לְחַנְּכוֹ.", "יָצָא", "זֶה", "שֶׁאֵינוֹ", "מִצְוָה", "לְחַנְּכוֹ.", "הִקְדִּים", "לוֹ", "שְׂכָרוֹ.", "כְּמִי", "שֶׁחֲנָכוֹ.", "נָתַן", "לוֹ", "שְׂכָרוֹ", "לְאַחַר", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ.", "כְּמִי", "שֶׁלֹּא", "חֲנָכוֹ.", "נְעָלוֹ.", "אִם", "הָיָה", "בְתוֹכוֹ", "חֲפָצִים.", "אֵת", "שֶׁדַּרְכּוֹ", "לִיבָּטֵל", "עָלֶיהָ.", "כְּמִי", "שֶׁחֲנָכוֹ.", "וְאִם", "לָאו.", "כְּמִי", "שֶׁלֹּא", "חֲנָכוֹ."]

abbrev returnsForHouse (built rebuiltFallen : Bool) : Bool := built && !rebuiltFallen
abbrev returnsForWife (betrothed remarriedDivorcee : Bool) : Bool := betrothed && !remarriedDivorcee

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 10).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 5).take 3 = ["פְּרָט", "לְשֶׁנָּפַל", "בֵּיתוֹ"]) ∧
    (returnsForHouse true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 14).take 5 = ["הַמַחֲזִיר", "אֶת", "גְּרוּשָׁתוֹ", "לֹא", "הָיָה"]) ∧
    (returnsForWife true d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhoReturnsFromTheBattleLine
