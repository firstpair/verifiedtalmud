import VerifiedTalmud.Catalog
/-! 6:3:4–5. Encode the objection as requiring the same side of the Jerusalem boundary for this comparison. Restrict the reversal to the festival offering and Sabbath. -/
namespace Talmud.JerusalemThresholdObjection
open Catalog

def paragraph4 : List String := ["אָמַר", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי.", "תִּיפְתָּר", "כְּמָאן", "דְּאָמַר.", "מֵאַסְקוּפַּת", "יְרוּשָׁלֵם", "וְלַחוּץ.", "מֵשִׁיבִין", "דָּבָר", "מִחוּץ", "לִירוּשָׁלֵם", "עַל", "דָּבָר", "שֶׁבִּירוּשָׁלֵם."]
def paragraph5 : List String := ["וְאִית", "בַּר", "נַשׁ", "אֲמַר", "לְרַבֵּיהּ.", "אוֹ", "חִילּוּף.", "לְפִי", "שֶׁהָיָה", "רִבִּי", "לִיעֶזֶר", "מְלַמְּדוֹ", "הֲלָכָה", "וּבָא", "שֶׁאֵין", "חֲגִיגָה", "דוֹחָה", "שַׁבָּת", "וְכָפַר", "בּוֹ", "בִּשְׁעַת", "הָדִּין.", "לְפוּם", "כֵּן", "הוּא", "אֲמַר", "לֵיהּ.", "אוֹ", "חִילּוּף."]

def words : List String := paragraph4 ++ paragraph5
abbrev comparable (insideA insideB : Bool) := insideA == insideB
abbrev consistentPractice (overrides : Bool) := !overrides

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 1).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי."]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 27).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 8).take 10 = ["מֵאַסְקוּפַּת", "יְרוּשָׁלֵם", "וְלַחוּץ.", "מֵשִׁיבִין", "דָּבָר", "מִחוּץ", "לִירוּשָׁלֵם", "עַל", "דָּבָר", "שֶׁבִּירוּשָׁלֵם."]) ∧
    (comparable false i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 32).take 8 = ["שֶׁאֵין", "חֲגִיגָה", "דוֹחָה", "שַׁבָּת", "וְכָפַר", "בּוֹ", "בִּשְׁעַת", "הָדִּין."]) ∧
    (consistentPractice o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.JerusalemThresholdObjection
