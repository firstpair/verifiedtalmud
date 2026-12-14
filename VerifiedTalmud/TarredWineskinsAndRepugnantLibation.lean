import VerifiedTalmud.Catalog
/-! 2:4:2. The first flag marks a tarred skin, the second that a Jew watched while it was made. Tarred skins are forbidden unless a Jew watched. The first flag marks repugnant circumstances, the second that the Gentile could have exchanged the skin. Rebbi Ba rules out a libation; the remaining fear is an exchange, which a watching Jew prevents. Rebbi Ba is the catalog’s rabbi-abba, whose aliases include this spelling. -/
namespace Talmud.TarredWineskinsAndRepugnantLibation
open Catalog

def words : List String := ["הלכה:", "נוֹדוֹת", "הַגּוֹיִם", "וְקַנְקַנֵּיהֶם", "כול׳.", "נוֹדוֹת", "הַגּוֹיִם", "גְּרוּדוֹת", "הֲרֵי", "אֵילּוּ", "מוּתָּרוֹת.", "זְפוּתוֹת", "הֲרֵי", "אֵילּוּ", "אֲסוּרוֹת.", "גּוֹי", "עוֹבְדָן", "וְדוֹבְבָן", "וְיִשְׂרָאֵל", "עוֹמֵד", "עַל", "גַּבָּיו", "כּוֹנֵס", "לְתוֹכָן", "יַיִן", "וְאֵינוֹ", "חוֹשֵׁשׁ.", "וְחָשׁ", "לוֹמַר.", "שֶׁמָּא", "נִיסֵּךְ", "הוּא.", "אָמַר", "רִבִּי", "בָּא.", "אֵינוֹ", "מָצוּי", "לְנַסֵּךְ", "עַל", "גַּבֵּי", "דָּבַר", "מָאוּס.", "מֵעַתָּה", "אֲפִילוּ", "אֵין", "יִשְׂרָאֵל", "עוֹמֵד", "עַל", "גַּבָּיו.", "אֲנִי", "אוֹמֵר.", "שֶׁמָּא", "הֶחֱלִיף."]

abbrev mayFill (tarred jewWatching : Bool) := !tarred || jewWatching
abbrev libationFeared (repugnant swapPossible : Bool) := !repugnant || swapPossible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 32).take 3 = ["אָמַר", "רִבִּי", "בָּא."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 11).take 4 = ["זְפוּתוֹת", "הֲרֵי", "אֵילּוּ", "אֲסוּרוֹת."]) ∧
    (mayFill true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 35).take 7 = ["אֵינוֹ", "מָצוּי", "לְנַסֵּךְ", "עַל", "גַּבֵּי", "דָּבַר", "מָאוּס."]) ∧
    (libationFeared true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TarredWineskinsAndRepugnantLibation
