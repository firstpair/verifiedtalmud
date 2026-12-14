import VerifiedTalmud.Catalog
/-! 1:10:2–3. For a roof three handbreadths, for a balcony ten. The flag marks a balcony. Rebbi Ḥiyya (the Tanna, rabbi-chiyya) taught that one who rolls rolls with the hand; the mishna, which allows hand and foot, speaks of a small roller, Rebbi Ḥiyya of a large one. The flags mark a large roller, use of the hand, and use of the foot. -/
namespace Talmud.ParapetHeightsAndTheLargeRoller
open Catalog

def paragraph2 : List String := ["הלכה:", "לְגַג", "שְׁלֹשָׁה", "וּלְמִרְפֶּסֶת", "עֲשָׂרָה."]
def paragraph3 : List String := ["שָׁפִין", "אֶת", "הַסְּדָקִין.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "הַשָּׁף", "שָׁף", "בָּרֶגֶל", "וְהַמְּעַגֵּל", "מְעַגֵּל", "בַּיָּד.", "מַתְנִיתָא", "בְּמַעֲגִילָה", "קְטַנָּה.", "וּמַה", "דְתַנֵּי", "רִבִּי", "חִיָיה", "בְּמַעֲגִילָה", "גְדוֹלָה."]

def words : List String := paragraph2 ++ paragraph3
abbrev minHeight (balcony : Bool) : Nat := if balcony then 10 else 3
abbrev rollerOk (large hand foot : Bool) := hand || (!large && foot)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 8).take 3 = ["תַּנֵּי", "רִבִּי", "חִיָיה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 4 = ["הלכה:", "לְגַג", "שְׁלֹשָׁה", "וּלְמִרְפֶּסֶת"]) ∧
    (minHeight false = 3 ∧ minHeight true = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 17).take 2 = ["מַתְנִיתָא", "בְּמַעֲגִילָה"]) ∧
    (rollerOk true false true = false ∧ rollerOk false false true = true ∧ rollerOk true true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ParapetHeightsAndTheLargeRoller
