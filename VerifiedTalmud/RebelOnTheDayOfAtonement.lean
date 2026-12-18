import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:6:4–5. The flags record a purification or certain reparation offering and that the Day has passed. The flags record that the sinner rebels against the Day and that it has passed. -/
namespace Talmud.RebelOnTheDayOfAtonement
open Catalog

def paragraph4 : List String := ["נִיחָא", "לֹא", "הוֹדַע.", "הוֹדַע.", "לֹא", "כֵן", "תַּנִּינָן.", "חַיְיבֵי", "חַטָּאוֹת", "וַאֲשָׁמוֹת", "וַודָּאִין", "שֶׁעָבַר", "עֲלֵיהֶן", "יוֹם", "הַכִּיפּוּרִים", "חַיָיבִין.", "וְחַיָיבֵי", "אֲשָׁמוֹת", "תְּלוּיִין", "פְּטוּרִין.", "אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה.", "בֵּין", "שֶׁנִּתְוַדָּע", "לֹו", "בָהֶן", "בֵּין", "שֶׁלֹּא", "נִתְוַודָּע", "לוֹ", "בָהֶן.", "[וְלָמָּה", "לֹא", "אָמַר", "בְּשֶׁלֹּא", "נִתְוַודָּע", "לֹו", "בָהֶן.]", "מִילְּתֵיהּ", "אָמְרָה.", "וַאֲפִילוּ", "לֹא", "נִתְוַדָּע", "לֹו", "בָהֶן", "יוֹם", "הַכִּיפּוּרִים", "מְכַפֵּר."]
def paragraph5 : List String := ["תַּמָּן", "תַּנִּינָן.", "עַל", "אֵילּוּ", "חַיָיבִין", "עַל", "זְדוֹנָן", "כָּרֵת", "וְעַל", "שִׁגְגָתָן", "חַטָּאת", "וְעַל", "לֹא", "הוֹדַע", "שֶׁלָּהֶם", "אָשָׁם", "תָּלוּי.", "וְלֹא", "כְבָר", "כִּיפֵּר", "יוֹם", "הַכִּיפּוּרִים.", "רִבִּי", "שִׁמְעוֹן", "בְּשֵׁם", "לֵוִי", "סוֹכִיָיה.", "בְּמוֹרֵד", "בְּיוֹם", "הַכִּיפּוּרִים", "הִיא", "מַתְנִיתָה."]

def words : List String := paragraph4 ++ paragraph5
abbrev stillLiable (certainOffering dayPassed : Bool) := certainOffering || !dayPassed
abbrev dayAtones (rebels dayPassed : Bool) := dayPassed && !rebels

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 21).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיה."]) else
  false


def participant (p : Person) : Bool :=
  if p = «simeon-citing-levi-of-sokho» then decide ((paragraph5.drop 22).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  if p = «levi-of-sokho» then decide ((paragraph5.drop 25).take 2 = ["לֵוִי", "סוֹכִיָיה."]) else
  false

theorem textualCase (c : Bool) :
    (participant «simeon-citing-levi-of-sokho» = true ∧
     participant «levi-of-sokho» = true) ∧
    ((inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 7).take 9 = ["חַיְיבֵי", "חַטָּאוֹת", "וַאֲשָׁמוֹת", "וַודָּאִין", "שֶׁעָבַר", "עֲלֵיהֶן", "יוֹם", "הַכִּיפּוּרִים", "חַיָיבִין."]) ∧
    (stillLiable c true = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (participant «simeon-citing-levi-of-sokho» = true ∧
     participant «levi-of-sokho» = true) ∧
    ((inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 78).take 5 = ["בְּמוֹרֵד", "בְּיוֹם", "הַכִּיפּוּרִים", "הִיא", "מַתְנִיתָה."]) ∧
    (dayAtones r true = false ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RebelOnTheDayOfAtonement
