import VerifiedTalmud.Catalog
/-! 10:1:5. Modeling a gift as one unit, removing a fault in Rabbi Yose ben Ḥanina’s image and adding a merit in Rabbi Elazar’s image agree on the outcome whenever at least one fault is recorded. When merits did not already lead, removing one fault makes them prevail exactly in a tie with at least one record on each side. -/
namespace Talmud.TiedMeritsAndOneRecord
open Catalog

def words : List String := ["רוּבּוֹ", "זְכִיּוֹת", "יוֹרֵשׁ", "גַּן", "עֵדֶן.", "רוּבּוֹ", "עֲבֵירוֹת", "יוֹרֵשׁ", "גֵּיהִנָּם.", "הָיָה", "מְעוּיָין.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "נוֹשֵׂא", "עֲווֹנוֹת", "אֵין", "כָּתוּב", "כָּאן", "אֶלָּא", "נוֹשֵׂא", "עָוֹן.", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "חוֹטֵף", "שְׁטָר", "אֶחָד", "מִן", "הָעֲבֵירוֹת", "וְהַזְּכִיּוֹת", "מַכְרִיעוֹת.", "אָמַר", "רִבִּי", "לָעְזָר.", "וּלְךָ", "יי", "חָסֶד", "כִּי", "אַתָּה", "תְשַׁלֵּם", "לְאִישׁ", "כְּמַעֲשֵׂהוּ.", "מַעֲשֵׂהוּ", "אֵין", "כָּתוּב", "כָּאן", "אֶלָּא", "כְּמַעֲשֵׂהוּ.", "וְאִין", "לֵית", "לֵיהּ", "אַתְּ", "יְהִיב", "לֵיהּ", "מִן", "דִּידָךְ.", "הִיא", "דַעְתֵּיהּ", "דְּרִבִּי", "לָעְזָר.", "רִבִּי", "לָעְזָר", "אָמַר", "וְרַב", "חֶסֶד", "מַטֶּה", "כְלַפֵּי", "חֶסֶד."]

def subtractFault (m f : Nat) := f-1 < m
def addMerit (m f : Nat) := f < m+1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 12).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 35).take 2 = ["רִבִּי", "לָעְזָר."]) else
  false

theorem textualCase (m f : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 27).take 7 = ["חוֹטֵף", "שְׁטָר", "אֶחָד", "מִן", "הָעֲבֵירוֹת", "וְהַזְּכִיּוֹת", "מַכְרִיעוֹת."] ∧
     (words.drop 51).take 8 = ["וְאִין", "לֵית", "לֵיהּ", "אַתְּ", "יְהִיב", "לֵיהּ", "מִן", "דִּידָךְ."]) ∧
    (0 < f → (subtractFault m f ↔ addMerit m f)) := by
  refine ⟨by decide, ?_⟩
  unfold subtractFault addMerit
  omega

theorem consequence (m f : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 9).take 2 = ["הָיָה", "מְעוּיָין."] ∧
     (words.drop 16).take 8 = ["נוֹשֵׂא", "עֲווֹנוֹת", "אֵין", "כָּתוּב", "כָּאן", "אֶלָּא", "נוֹשֵׂא", "עָוֹן."]) ∧
    (m ≤ f → (subtractFault m f ↔ m = f ∧ 0 < f)) := by
  refine ⟨by decide, ?_⟩
  unfold subtractFault
  omega

end Talmud.TiedMeritsAndOneRecord
