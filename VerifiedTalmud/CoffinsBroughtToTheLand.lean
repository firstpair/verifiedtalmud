import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 12:3:17. The first flag marks one who lived abroad, the second burial in the Land. He reads against them: you made My inheritance an abomination in life and come to defile My Land in death. Rebbi Eleazar is taken as Rabbi Elazar ben Pedat. The flags mark burial in the Land and that a clod of its earth was placed on the coffin on arrival; the verse “and His land atones for His people” applies. -/
namespace Talmud.CoffinsBroughtToTheLand
open Catalog

def words : List String := ["דִּבְרִבִּי", "בַּר", "קִירִיָּא", "וְרִבִּי", "אֶלְעָזָר", "הֲווֹן", "מְטַיְילִין", "בְּאִיסְטַרִין.", "רָאוּ", "אֲרוֹנוֹת", "שֶׁהֵן", "בָּאוֹת", "מֵחוּצָה", "לָאָרֶץ", "לָאָרֶץ.", "אָמַר", "רִבִּי", "בַּר", "קִירִיָּא", "רִבִּי", "לָעְזָר.", "מַה", "הוֹעִילוּ", "אֵילּוּ.", "אֲנִי", "קוֹרֵא", "עֲלֵיהֶן", "נַחֲלָתִי", "שַׂמְתֶּם", "לְתוֹעֵבָה", "בְּחַיֵּיכְם.", "וַתָּבוֹאוּ", "וַתְּטַמְּאוּ", "אֶת", "אַרְצִי", "בְּמִיתַתְכֶן.", "אָמַר", "לֵיהּ.", "כֵּיוָן", "שֶׁמַּגִּיעִין", "לְאֶרֶץ", "יִשְׂרָאֵל", "הָיוּ", "נוֹטְלִין", "גּוּשׁ", "עָפָר", "וּמַנִּיחִין", "עַל", "אֲרוֹנָן.", "דִּכְתִיב", "וְכִפֶּר", "אַדְמָתוֹ", "עַמּוֹ."]

abbrev objection (livedAbroad buriedHere : Bool) : Bool := livedAbroad && buriedHere
abbrev atoned (buriedHere clodPlaced : Bool) : Bool := buriedHere && clodPlaced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 3 = ["וְרִבִּי", "אֶלְעָזָר", "הֲווֹן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rebbi-bar-qiria» then decide ((words.drop 15).take 4 = ["אָמַר", "רִבִּי", "בַּר", "קִירִיָּא"]) else
  if p = «jeremiah» then decide ((words.drop 27).take 3 = ["נַחֲלָתִי", "שַׂמְתֶּם", "לְתוֹעֵבָה"]) else
  false

theorem textualCase (l b : Bool) :
    (participant «rebbi-bar-qiria» = true ∧
     participant «jeremiah» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 21).take 3 = ["מַה", "הוֹעִילוּ", "אֵילּוּ."]) ∧
    (objection true true = true ∧ (objection l b = true → l = true ∧ b = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

theorem consequence (c : Bool) :
    (participant «rebbi-bar-qiria» = true ∧
     participant «jeremiah» = true) ∧
    ((inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 50).take 3 = ["וְכִפֶּר", "אַדְמָתוֹ", "עַמּוֹ."]) ∧
    (atoned true c = c ∧ atoned false c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CoffinsBroughtToTheLand
