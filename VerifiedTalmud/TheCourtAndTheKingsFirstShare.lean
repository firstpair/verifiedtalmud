import VerifiedTalmud.Catalog
/-! 2:5:1–2. For the discretionary decision described here the stated court has seventy-one members. Two equal groups of thirty-five would leave one member. The gloss cites David when discussing the king’s right of way. The mishna separately places the king first in selection. The order records priority alone. -/
namespace Talmud.TheCourtAndTheKingsFirstShare
open Catalog

def paragraph1 : List String := ["משנה:", "וּמוֹצִיא", "לְמִלְחֶמֶת", "הָרְשׁוּת", "עַל", "פִּי", "בֵית", "דִּין", "שֶׁל", "שִׁבְעִים", "וְאֶחָד.", "וּפוֹרֵץ", "לַעֲשׂוֹת", "לוֹ", "דֶרֶךְ", "וְאֵין", "מְמַחִין", "בְּיָדוֹ.", "דֶּרֶךְ", "הַמֶּלֶךְ", "אֵין", "לוֹ", "שִׁעוּר.", "וְכָל", "הָעָם", "בּוֹזְזִין", "וְנוֹתְנִין", "לְפָנָיו", "וְהוּא", "נוֹטֵל", "חֵלֶק", "בְּרֹאשׁ."]
def paragraph2 : List String := ["הלכה:", "וּמוֹצִיא", "לְמִלְחֶמֶת", "הָרְשׁוּת", "כול׳.", "דִּכְתִיב", "עַל", "פִּיו", "יֵצְאוּ", "וְעַל", "פִּיו", "יָבֹאוּ.", "וּפוֹרֵץ", "לַעֲשׂוֹת", "לוֹ", "דֶרֶךְ.", "דִּכְתִיב", "נָהֲגוּ", "לִפְנֵי", "הַמִּקְנֶה", "וַיֹּאמְרוּ", "זֶה", "שְׁלַל", "דָּוִד."]

def words : List String := paragraph1 ++ paragraph2
abbrev statedCourt : Nat := 71
abbrev firstChoice (rest : List String) := "king" :: rest

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 55).take 1 = ["דָּוִד."]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     (words.drop 4).take 7 = ["עַל", "פִּי", "בֵית", "דִּין", "שֶׁל", "שִׁבְעִים", "וְאֶחָד."]) ∧
    (statedCourt = 35 + 35 + 1 ∧ statedCourt % 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     (words.drop 28).take 4 = ["וְהוּא", "נוֹטֵל", "חֵלֶק", "בְּרֹאשׁ."] ∧
     (words.drop 52).take 4 = ["וַיֹּאמְרוּ", "זֶה", "שְׁלַל", "דָּוִד."]) ∧
    ((firstChoice ["others"]).head? = some "king" ∧ words.getLast? = some "דָּוִד.") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheCourtAndTheKingsFirstShare
