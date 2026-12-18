import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 10:1:2–3. The flags record a dry onion and whether the vegetable is a leek. Whole or cut and the direction of the mixture are left out. The explanation reported in the name of Rabbi Ba bar Mamal concerns lentils that have released their liquid. -/
namespace Talmud.OnionInLentils
open Catalog

def paragraph2 : List String := ["הלכה:", "בָּצָל", "שֶׁנְּתָנוֹ", "לְתוֹךְ", "עֲדָשִׁים", "כו׳.", "רִבִּי", "חִזְקִיָּה", "רַב", "אָחָא", "בְשֵׁם", "רִבִּי", "בָּא", "בַּר", "מָמָל", "מַתְנִיתִין", "בְּשֶׁהוֹצִיאוּ", "עֲדָשִׁים", "מֵימֵיהֶן", "שֶׁעֲדָשִׁים", "צוֹפְדּוֹת", "אוֹתוֹ", "שֶׁלֹּא", "יִבְלַע.", "וּכְמַה", "דְאַתְּ", "אָמַר", "עֲדָשִׁים", "צוֹפְדוֹת", "אוֹתוֹ", "שֶׁלֹּא", "יִבְלַע.", "וְדִכְוָותָהּ", "עֲדָשִׁים", "צוֹפְדוֹת", "אוֹתוֹ", "שֶׁלֹּא", "יִתֵּן."]
def paragraph3 : List String := ["מַתְנִיתִין", "בְּבָצָל", "שֶׁל", "חוּלִין", "שֶׁנְּתָנוֹ", "לְתוֹךְ", "עֲדָשִׁין", "שֶׁל", "תְּרוּמָה.", "אֲבָל", "בְּבָצָל", "שֶׁל", "תְּרוּמָה", "שֶׁנְּתָנוֹ", "לְתוֹךְ", "עֲדָשִׁין", "שֶׁל", "חוּלִין", "לֹא", "בְדָא.", "בְּיָבֵשׁ", "אֲבָל", "בְּלַח", "אָסוּר.", "בְּבָצָל", "אֲבָל", "בְּקֵפַלּוֹטוֹת", "בֵּין", "לַח", "בֵּין", "יָבֵשׁ", "בֵּין", "שָׁלֵם", "בֵּין", "מְחוּתָּךְ", "אָסוּר."]

def words : List String := paragraph2 ++ paragraph3
abbrev permittedOnion (dry leek : Bool) := dry && !leek

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 12).take 3 = ["בָּא", "בַּר", "מָמָל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((paragraph2.drop 6).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rav-aha» then decide ((paragraph2.drop 8).take 2 = ["רַב", "אָחָא"]) else
  false

theorem textualCase (d k : Bool) :
    (participant «rabbi-hizkiyah» = true ∧
     participant «rav-aha» = true) ∧
    ((inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 58).take 7 = ["בְּיָבֵשׁ", "אֲבָל", "בְּלַח", "אָסוּר.", "בְּבָצָל", "אֲבָל", "בְּקֵפַלּוֹטוֹת"]) ∧
    (permittedOnion d k = true ↔ d = true ∧ k = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> cases k <;> decide

theorem consequence (d : Bool) :
    (participant «rabbi-hizkiyah» = true ∧
     participant «rav-aha» = true) ∧
    ((inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 19).take 5 = ["שֶׁעֲדָשִׁים", "צוֹפְדּוֹת", "אוֹתוֹ", "שֶׁלֹּא", "יִבְלַע."]) ∧
    (permittedOnion d true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.OnionInLentils
