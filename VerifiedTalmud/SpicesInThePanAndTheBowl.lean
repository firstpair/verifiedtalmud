import VerifiedTalmud.Catalog
/-! 3:5:1. The opening view distinguishes pan or pot from bowl or tray. This comparison fixes the stated hot contents. Following the aligned reading, either vinegar or fish sauce triggers the exception regardless of vessel. -/
namespace Talmud.SpicesInThePanAndTheBowl
open Catalog

def words : List String := ["משנה:", "הָאִילְפָס", "וְהַקְּדֵירָה", "שֶׁהֶעֱבִירָן", "מְרוּתָּחִין", "לֹא", "יִתֵּן", "לְתוֹכָן", "תַּבְלִין", "אֲבָל", "נוֹתֵן", "הוּא", "לְתוֹךְ", "הַקְּעָרָה", "אוֹ", "לְתוֹךְ", "הַתַּמְחוּי.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "לַכֹּל", "הוּא", "נוֹתֵן", "חוּץ", "מִדָּבָר", "שֶׁיֶּשׁ", "בּוֹ", "חוֹמֶץ", "וָצִיר:"]

abbrev spice (yehudah original vinegar brine : Bool) := if yehudah then !(vinegar || brine) else !original

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (v b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 4 = ["הָאִילְפָס", "וְהַקְּדֵירָה", "שֶׁהֶעֱבִירָן", "מְרוּתָּחִין"] ∧
     (words.drop 9).take 5 = ["אֲבָל", "נוֹתֵן", "הוּא", "לְתוֹךְ", "הַקְּעָרָה"]) ∧
    (spice false true v b = false ∧ spice false false v b = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases b <;> decide

theorem consequence (o v b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 6 = ["חוּץ", "מִדָּבָר", "שֶׁיֶּשׁ", "בּוֹ", "חוֹמֶץ", "וָצִיר:"]) ∧
    (spice true o v b = true ↔ v = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases v <;> cases b <;> decide

end Talmud.SpicesInThePanAndTheBowl
