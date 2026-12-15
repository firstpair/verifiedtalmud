import VerifiedTalmud.Catalog
/-! 4:4:10–11. The first flag marks gold fed to ostriches, the second gold buried in manure for seven years. Either way it is refined. The first flag marks gold that can be drawn like wax, the second a ruler who owned some. Hadrian had an egg’s weight of it and Diocletian a Gordian denar’s. -/
namespace Talmud.HadriansEggOfDrawnGold
open Catalog

def paragraph10 : List String := ["זָהָב", "מְזוקָּק.", "שֶׁהָיוּ", "מְחַתְּכִין", "אוֹתוֹ", "כְזֵתִים", "וְטָחִים", "אוֹתוֹ", "בָצֵק", "וּמַאֲכִילִין", "אוֹתוֹ", "לְנַעֲמִיּוֹת.", "וְהֵן", "מָסַנְנוֹת", "אוֹתוֹ.", "וְיֵשׁ", "אוֹמְרִים.", "שֶׁהָיוּ", "טוֹמְנִין", "אוֹתוֹ", "בַזֶּבֶל", "שֶׂבַע", "שָׂנִים."]
def paragraph11 : List String := ["זָהָב", "שָּׂחוּט.", "שֶׁהָיָה", "נִמְשַׁךְ", "כְּשַׁעֲוָה.", "אַדְּרִיָינוּס", "הָיָה", "לוֹ", "מִשְׁקַל", "בִּיצָה.", "דִּוֹקְלֵטִיָּנוּס", "הָיָה", "לוֹ", "מִשְׁקַל", "דֵּינָר", "גּוֹרְדִּינוֹן."]

def words : List String := paragraph10 ++ paragraph11
abbrev refined (fedToOstriches buriedInManure : Bool) : Bool := fedToOstriches || buriedInManure
abbrev drawnGold (drawnLikeWax heldByRuler : Bool) : Bool := drawnLikeWax && heldByRuler

def inPassage (p : Person) : Bool :=
  if p = «hadrian» then decide ((words.drop 28).take 1 = ["אַדְּרִיָינוּס"]) else
  if p = «diocletian» then decide ((words.drop 33).take 1 = ["דִּוֹקְלֵטִיָּנוּס"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «hadrian» = true ∧
     inPassage «diocletian» = true ∧
     (words.drop 17).take 6 = ["שֶׁהָיוּ", "טוֹמְנִין", "אוֹתוֹ", "בַזֶּבֶל", "שֶׂבַע", "שָׂנִים."]) ∧
    (refined o true = true ∧ refined true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (h : Bool) :
    (inPassage «hadrian» = true ∧
     inPassage «diocletian» = true ∧
     (words.drop 28).take 5 = ["אַדְּרִיָינוּס", "הָיָה", "לוֹ", "מִשְׁקַל", "בִּיצָה."]) ∧
    (drawnGold true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HadriansEggOfDrawnGold
