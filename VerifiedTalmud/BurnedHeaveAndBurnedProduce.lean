import VerifiedTalmud.Catalog
/-! 4:2:2–3. Rebbi Eleazar (Rabbi Elazar ben Pedat) in the name of Rebbi Hoshaiah (taken as Rabbi Oshaya): like a worker who does not trust his employer and separates again. The flags mark trust and a separation already made. If the produce burns, the heave is void; if the heave burns, it becomes holy retroactively once the produce is eaten. The flags mark burned produce and eaten produce. -/
namespace Talmud.BurnedHeaveAndBurnedProduce
open Catalog

def paragraph2 : List String := ["הלכה:", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָה", "עָשׂוּ", "אוֹתָהּ", "כְּפוֹעֵל", "שֶׁאֵינוֹ", "מַאֲמִין", "לְבַעַל", "הַבַּיִת."]
def paragraph3 : List String := ["פְּשִׁיטָא", "הָדָא", "מִילְתָא", "נִשְׂרְפוּ", "הַפֵּירוֹת", "הַתְּרוּמָה", "בְטֵילָה.", "נִשְׂרְפָה", "הַתְּרוּמָה", "לִכְשֶׁיֵאָכְלוּ", "הַפֵּירוֹת", "קָדְשָׁה", "הַתְּרוּמָה", "לְמַפְרֵעַ."]

def words : List String := paragraph2 ++ paragraph3
abbrev separatesAgain (trusts : Bool) (separated : Bool) := separated && !trusts
abbrev holy (fruitsBurned fruitsEaten : Bool) := !fruitsBurned && fruitsEaten

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 3 = ["רִבִּי", "לָעְזָר", "בְּשֵׁם"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 3).take 3 = ["בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָה"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 6).take 6 = ["עָשׂוּ", "אוֹתָהּ", "כְּפוֹעֵל", "שֶׁאֵינוֹ", "מַאֲמִין", "לְבַעַל"]) ∧
    (separatesAgain t s = true ↔ s = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (b e : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 16).take 3 = ["נִשְׂרְפוּ", "הַפֵּירוֹת", "הַתְּרוּמָה"]) ∧
    (holy true e = false ∧ (holy b e = true ↔ b = false ∧ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

end Talmud.BurnedHeaveAndBurnedProduce
