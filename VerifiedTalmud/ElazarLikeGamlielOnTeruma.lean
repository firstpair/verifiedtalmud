import VerifiedTalmud.Catalog
/-! 3:6:4. The first flag records that the law follows Rabban Gamliel; the second, that his view matches that of Rabban Gamliel, whom the law follows. Neither is linked to a catalog entry because each name has more than one bearer. Count Rabbi Abbahu and Rabbi Yoḥanan. -/
namespace Talmud.ElazarLikeGamlielOnTeruma
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "אַתָיָא", "דְרִבִּי", "אֶלְעָזָר", "בֵּירִבִּי", "צָדוֹק", "כְּרַבָּן", "גַּמְלִיאֵל.", "כְּמַה", "דְרַבָּן", "גַּמְלִיאֵל", "אָמַר", "מַה", "שָׁנֵי", "בֵין", "חוּלִין", "לִתְרוּמָה.", "כֵּן", "רִבִּי", "אֶלְעָזָר", "בֵּירִבִּי", "צָדוֹק", "אָמַר", "מַה", "שָׁנוּ", "בֵין", "חוּלִין", "לִתְרוּמָה.", "כָּמַה", "דְתֵימַר.", "הֲלָכָה", "כְרַבָּן", "גַּמְלִיאֵל.", "וְדִכְוָותָה.", "הֲלָכָה", "כְרִבִּי", "אֶלְעָזָר", "בֵּירִבִּי", "צָדוֹק."]

abbrev lawFollows (gamlielAccepted sameView : Bool) := gamlielAccepted && sameView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 5 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 7 = ["אַתָיָא", "דְרִבִּי", "אֶלְעָזָר", "בֵּירִבִּי", "צָדוֹק", "כְּרַבָּן", "גַּמְלִיאֵל."]) ∧
    (lawFollows true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a y : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 3 = ["הֲלָכָה", "כְרַבָּן", "גַּמְלִיאֵל."]) ∧
    (a = 1 → y = 1 → a + y = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ElazarLikeGamlielOnTeruma
