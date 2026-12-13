import VerifiedTalmud.Catalog
/-! 6:4:1. After relinquishing rights, Rabbi Meir and Rabbi Yehuda differ exactly on inadvertent carrying in the modeled cases. Only a deliberate act produces prohibition in both views. -/
namespace Talmud.MeirRenouncedDomain
open Catalog

def words : List String := ["משנה:", "מֵאֵימָתַי", "נוֹתְנִין", "רְשׁוּת", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "מִבְּעוֹד", "יוֹם", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "מִשֶּׁתֶּחֱשָׁךְ.", "מִי", "שֶׁנָּתַן", "רְשׁוּתוֹ", "וְהוֹצִיא", "בֵּין", "שׁוֹגֵג", "בֵּין", "מֵזִיד", "הֲרֵי", "זֶה", "אוֹסֵר", "עָלָיו", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "מֵזִיד", "אוֹסֵר", "שׁוֹגֵג", "אֵינוֹ", "אוֹסֵר:"]

def prohibits (meir carried intentional : Bool) := carried && (meir || intentional)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 26).take 2 = ["רִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 28).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (c i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 15 = ["מִי", "שֶׁנָּתַן", "רְשׁוּתוֹ", "וְהוֹצִיא", "בֵּין", "שׁוֹגֵג", "בֵּין", "מֵזִיד", "הֲרֵי", "זֶה", "אוֹסֵר", "עָלָיו", "דִּבְרֵי", "רִבִּי", "מֵאִיר."] ∧
     (words.drop 28).take 8 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "מֵזִיד", "אוֹסֵר", "שׁוֹגֵג", "אֵינוֹ", "אוֹסֵר:"]) ∧
    (prohibits true c i ≠ prohibits false c i ↔ c = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem consequence (c i : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 8 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "מֵזִיד", "אוֹסֵר", "שׁוֹגֵג", "אֵינוֹ", "אוֹסֵר:"]) ∧
    ((prohibits true c i = true ∧ prohibits false c i = true) ↔ c = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

end Talmud.MeirRenouncedDomain
