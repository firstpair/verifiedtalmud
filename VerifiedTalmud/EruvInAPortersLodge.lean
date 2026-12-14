import VerifiedTalmud.Catalog
/-! 8:4:1–2. The first flag says the place is a porter’s lodge, porch or balcony; the second that the householder retains rights of use there, Rebbi Jehudah’s exception. A dweller forbids only in a storeroom where the householder retains no use. The first flag says the eruv lies in a porter’s lodge; the second that the lodge is shared by many. Rav limits the mishna to a lodge of a single family. -/
namespace Talmud.EruvInAPortersLodge
open Catalog

def paragraph1 : List String := ["משנה:", "הַנוֹתֵן", "אֶת", "עֵירוּבוֹ", "בְּבֵית", "שַׁעַר", "בְּאֶכְסֶדְרָה", "וּמַרְפֶּסֶת", "אֵינוֹ", "עֵירוּב", "וְהַדָּר", "שָׁם", "אֵינוֹ", "אוֹסֵר", "עָלָיו.", "בְּבֵית", "הַתֶּבֶן", "בְּבֵית", "הַבָּקָר", "בְּבֵית", "הָעֵצִים", "בְּבֵית", "הָאוֹצָרוֹת", "הֲרֵי", "זֶה", "עֵירוּב", "וְהַדָּר", "שָׁם", "אוֹסֵר", "עָלָיו.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "אִם", "יֵשׁ", "שָׁם", "תְּפוּסַת", "יָד", "שֶׁל", "בַעַל", "הַבַּיִת", "אֵינוֹ", "אוֹסֵר", "עָלָיו:"]
def paragraph2 : List String := ["הלכה:", "פיס׳.", "רִבִּי", "יְהוּדָה", "בְשֵׁם", "רַב.", "הָדָא", "דְאַתָּ", "מַר", "בְּבֵית", "שַׁעַר", "שֶׁלְיָחִיד.", "אֲבָל", "בְּבֵית", "שַׁעַר", "שֶׁלְרַבִּים", "הֲרֵי", "זֶה", "עֵירובּ", "וְהַדָּר", "שָׁם", "אוֹסֵר", "עָלֶיךָ."]

def words : List String := paragraph1 ++ paragraph2
abbrev dwellerForbids (isLodge ownerRetainsUse : Bool) : Bool := !isLodge && !ownerRetainsUse
abbrev eruvValid (isLodge sharedLodge : Bool) : Bool := !isLodge || sharedLodge

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 4 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "אִם"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 46).take 3 = ["רִבִּי", "יְהוּדָה", "בְשֵׁם"]) else
  if p = «rav» then decide ((words.drop 48).take 2 = ["בְשֵׁם", "רַב."]) else
  false

theorem textualCase (l u : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 13 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "אִם", "יֵשׁ", "שָׁם", "תְּפוּסַת", "יָד", "שֶׁל", "בַעַל", "הַבַּיִת", "אֵינוֹ", "אוֹסֵר"]) ∧
    (dwellerForbids l u = true ↔ l = false ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases u <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 56).take 7 = ["אֲבָל", "בְּבֵית", "שַׁעַר", "שֶׁלְרַבִּים", "הֲרֵי", "זֶה", "עֵירובּ"]) ∧
    (eruvValid true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EruvInAPortersLodge
