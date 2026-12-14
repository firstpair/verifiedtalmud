import VerifiedTalmud.Catalog
/-! 9:5:1. The flags mark Rebbi Jehudah’s view and a covered passage. He permits carrying beneath it; the Sages forbid. He permits an eruv in an alley open at both ends; the Sages forbid it there, though both allow it in a closed alley. -/
namespace Talmud.UpperStoryOverTwoHouses
open Catalog

def words : List String := ["משנה:", "הַבּוֹנֶה", "עֲלִיָיה", "עַל", "גַּבֵּי", "שְׁנֵי", "בָתִּים", "וְכֵן", "גְּשָׁרִים", "הַמְפוּלָּשִׁין", "מְטַלְטְלִין", "תַּחְתֵּיהֶן", "בַּשַּׁבָּת", "דִּבְרֵי", "רִבִּי", "יְהוּדָה", "וַחֲכָמִים", "אוֹסְרִין.", "וְעוֹד", "אָמַר", "רִבִּי", "יְהוּדָה", "מְעָרְבִין", "בְּמָבוֹי", "הַמְפוּלָּשׁ", "וַחֲכָמִים", "אוֹסְרִין:"]

abbrev mayCarry (yehudaView roofedOver : Bool) := yehudaView && roofedOver
abbrev mayJoinOpenAlley (yehudaView openAtBothEnds : Bool) := yehudaView || !openAtBothEnds

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 3 = ["דִּבְרֵי", "רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 3 = ["מְטַלְטְלִין", "תַּחְתֵּיהֶן", "בַּשַּׁבָּת"]) ∧
    (mayCarry true true = true ∧ mayCarry false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 22).take 3 = ["מְעָרְבִין", "בְּמָבוֹי", "הַמְפוּלָּשׁ"]) ∧
    (mayJoinOpenAlley y false = true ∧ mayJoinOpenAlley false true = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.UpperStoryOverTwoHouses
