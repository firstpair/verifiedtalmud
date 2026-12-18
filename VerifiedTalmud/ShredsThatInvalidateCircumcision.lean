import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:1:17. View 1 is what Rabbi Avina reports from Rabbi Yirmeya; view 2 is Rabbi Yose ben Yose. The Rabbi Aḥa of the last statement is not identified here. Both acts are needed. -/
namespace Talmud.ShredsThatInvalidateCircumcision
open Catalog

def words : List String := ["תַּמָּן", "תִּנִּינָן.", "אֵילּוּ", "הֵן", "צִיצִין", "הַמְעַכְּבִין", "אֶת", "הַמִּילָה.", "רִבִּי", "אֲבִינָא", "בְשֵׁם", "רִבִּי", "יִרְמְיָה.", "בְּחוֹפֶה", "רוֹב", "גּוֹבְהָהּ", "שֶׁלָּעֲטָרָה.", "רִבִּי", "יוֹסֵי", "בֶן", "יוֹסֵי", "אָמַר.", "בְּחוֹפֶה", "רוֹב", "גַּגָּהּ", "שֶׁלָּעֲטָרָה.", "רִבִּי", "טֵבִי", "בְשֵׁם", "שְׁמוּאֵל.", "בּוֹדְקִין", "אוֹתוֹ", "בְּשָׁעָה", "שֶׁהוּא", "מַקְשֶׁה.", "מָל", "וְלֹא", "פָרַע", "אֶת", "הַמִּילָה", "כִּילּוּ", "לֹא", "מָל.", "תַּנֵּי", "וְעָנוּשׁ", "כָּרֵת.", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "הָדָא", "דְתֵימַר", "בְּשֶׁאֵין", "בַּיּוֹם", "כְּדֵי", "לְמָרֵק.", "אֲבָל", "אִם", "יֵשׁ", "בַּיּוֹם", "כְּדֵי", "לְמָרֵק", "מְמָרֵק", "וְאֵינוֹ", "חוֹשֵׁשׁ."]

abbrev invalid (view : Nat) (mostOfHeight mostOfTop : Bool) := if view = 1 then mostOfHeight else mostOfTop
abbrev circumcised (cut uncovered : Bool) := cut && uncovered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avina» then decide ((words.drop 8).take 2 = ["רִבִּי", "אֲבִינָא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 11).take 2 = ["רִבִּי", "יִרְמְיָה."]) else
  if p = «rebbi-yose-b-yose» then decide ((words.drop 17).take 4 = ["רִבִּי", "יוֹסֵי", "בֶן", "יוֹסֵי"]) else
  if p = «rebbi-tebi» then decide ((words.drop 26).take 2 = ["רִבִּי", "טֵבִי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 29).take 1 = ["שְׁמוּאֵל."]) else
  if p = «rabbi-abahu» then decide ((words.drop 49).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 46).take 2 = ["רִבִּי", "אָחָא"]) else
  false

theorem textualCase (h t : Bool) :
    (participant «rav-aha» = true) ∧
    ((inPassage «rabbi-avina» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rebbi-yose-b-yose» = true ∧
     inPassage «rebbi-tebi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 13).take 4 = ["בְּחוֹפֶה", "רוֹב", "גּוֹבְהָהּ", "שֶׁלָּעֲטָרָה."] ∧
     (words.drop 22).take 4 = ["בְּחוֹפֶה", "רוֹב", "גַּגָּהּ", "שֶׁלָּעֲטָרָה."]) ∧
    ((invalid 1 h t = true ↔ h = true) ∧ (invalid 2 h t = true ↔ t = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> cases t <;> decide

theorem consequence (u : Bool) :
    (participant «rav-aha» = true) ∧
    ((inPassage «rabbi-avina» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rebbi-yose-b-yose» = true ∧
     inPassage «rebbi-tebi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 35).take 8 = ["מָל", "וְלֹא", "פָרַע", "אֶת", "הַמִּילָה", "כִּילּוּ", "לֹא", "מָל."]) ∧
    (circumcised true u = true ↔ u = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ShredsThatInvalidateCircumcision
