import VerifiedTalmud.Catalog
/-! 3:8:2. The first flag says the place is reached by the running horse; the second that it still casts a shadow there. The city extends up to the point where the running horse no longer casts a shadow. Every place the running horse reaches while it still casts a shadow is included. -/
namespace Talmud.HorseWithoutAShadow
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "סִימוֹן", "בְשֵׁם", "רִבִּי", "יוֹשׁוּעַ", "בֶּן", "לֵוִי.", "כָּתוּב", "בַּיּוֹם", "הַהוּא", "יִהְיֶה", "(על)", "כָל", "מְצִילּוֹת", "הַסּוּס", "קוֹדֶשׁ", "וגו׳.", "עַד", "מָקוֹם", "שֶׁהַסּוּס", "רָץ", "וְאֵינוֹ", "עוֹשֶׂה", "צֵל."]

abbrev inExtendedCity (horseRunning castsShadow : Bool) : Bool := horseRunning && castsShadow

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((words.drop 1).take 3 = ["רִבִּי", "סִימוֹן", "בְשֵׁם"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 4).take 4 = ["רִבִּי", "יוֹשׁוּעַ", "בֶּן", "לֵוִי."]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 18).take 7 = ["עַד", "מָקוֹם", "שֶׁהַסּוּס", "רָץ", "וְאֵינוֹ", "עוֹשֶׂה", "צֵל."]) ∧
    (inExtendedCity r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 11).take 6 = ["יִהְיֶה", "(על)", "כָל", "מְצִילּוֹת", "הַסּוּס", "קוֹדֶשׁ"]) ∧
    (inExtendedCity true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HorseWithoutAShadow
