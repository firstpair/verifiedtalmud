import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 10:5:6–7. A true flag marks something belonging to the public. Rabbi Yaakov bar Zavdi then reports a question about this answer. True asks about making food susceptible and false about imparting impurity. The value says whether the brine has that effect. -/
namespace Talmud.PublicPropertyAndLocustBrine
open Catalog

def paragraph6 : List String := ["עַל", "יְדֵי", "עִילָּה", "גְּבוּנְתָה", "אִיקַלְקֵלַת.", "שָׁאַל", "רִבִּי", "חַגַּיי", "לְרִבִּי", "בָּא", "בַּר", "זַבְדָּא", "אָמַר", "לֵיהּ", "דָּבָר", "שֶׁל", "רַבִּים", "אֵינוֹ", "נֶאֱסָר.", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "אָמַר", "רִבִּי", "יִצְחָק", "שָׁאַל", "וְאִילֵּין", "אִגַּרְתָּא", "לֹא", "גַיֻיס", "לוּקֹס", "כְּתִיב", "בָּהֶן", "וְאַתְּ", "אָמַר", "עַל", "יְדֵי", "עִילָּה."]
def paragraph7 : List String := ["הֵעִיד", "רִבִּי", "צָדוֹק", "עַל", "צִיר", "חֲגָבִים", "טְמֵאִים", "שֶׁהוּא", "טָהוֹר.", "מַהוּ", "טָהוֹר", "טָהוֹר", "מִלְּהַכְשִׁיר.", "הָא", "לְטַמֵּא", "אֲפִילוּ", "כָּל", "שֶׁהוּא", "מְטַמֵּא."]

def words : List String := paragraph6 ++ paragraph7
abbrev prohibited (ofPublic : Bool) := !ofPublic
abbrev brine (preparing : Bool) := !preparing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 7).take 1 = ["חַגַּיי"]) else
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 9).take 3 = ["בָּא", "בַּר", "זַבְדָּא"]) else
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 20).take 3 = ["יַעֲקֹב", "בַּר", "זַבְדִּי"]) else
  if p = «rabbi-tzadok-(i)» then decide ((words.drop 41).take 1 = ["צָדוֹק"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((paragraph6.drop 24).take 2 = ["רִבִּי", "יִצְחָק"]) else
  if p = «caius-lycus-terumot» then decide ((paragraph6.drop 30).take 2 = ["גַיֻיס", "לוּקֹס"]) else
  false

theorem textualCase (p : Bool) :
    (participant «rabbi-yitzhak» = true ∧
     participant «caius-lycus-terumot» = true) ∧
    ((inPassage «rabbi-haggai» = true ∧
     inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-tzadok-(i)» = true ∧
     (words.drop 14).take 5 = ["דָּבָר", "שֶׁל", "רַבִּים", "אֵינוֹ", "נֶאֱסָר."]) ∧
    (prohibited p = false ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (q : Bool) :
    (participant «rabbi-yitzhak» = true ∧
     participant «caius-lycus-terumot» = true) ∧
    ((inPassage «rabbi-haggai» = true ∧
     inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-tzadok-(i)» = true ∧
     (words.drop 50).take 8 = ["טָהוֹר", "מִלְּהַכְשִׁיר.", "הָא", "לְטַמֵּא", "אֲפִילוּ", "כָּל", "שֶׁהוּא", "מְטַמֵּא."]) ∧
    (brine q = false ↔ q = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.PublicPropertyAndLocustBrine
