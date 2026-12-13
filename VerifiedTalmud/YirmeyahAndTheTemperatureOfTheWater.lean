import VerifiedTalmud.Catalog
/-! 4:11:4. Restrict the model to this one rule about mixing. A change in temperature affects whether the conduct conflicts with the rule precisely when mixing occurs. Abstaining from mixing conforms in both cases. Observing that someone abstained and conformed therefore cannot reveal whether mixing was permitted. -/
namespace Talmud.YirmeyahAndTheTemperatureOfTheWater
open Catalog

def words : List String := ["רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "חִיָיה", "בַּר", "בָּא.", "זֶה", "שֶׁמּוֹזֵג.", "בַּחַמִּין", "אָסוּר.", "בַּצּוֹנִין", "מוּתָּר.", "יָבוֹא", "עָלַי", "שֶׁלֹּא", "עָשִׂיתִי", "מִיָּמַיי.", "רִבִּי", "יָסָא", "אֲזַל", "לְצוֹר.", "חַמְתּוֹן", "שְׁתַן", "חֲמַר", "וַחֲמִימִין", "וַאֲרַמָּיָיא", "מְזַג.", "אֲמַר", "לוֹן.", "מַה", "שְׁרָא", "לְכוֹן."]

def conforms (hot mixed : Bool) := !hot || !mixed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 3).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא."]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 7).take 2 = ["זֶה", "שֶׁמּוֹזֵג."] ∧
     (words.drop 9).take 2 = ["בַּחַמִּין", "אָסוּר."] ∧
     (words.drop 11).take 2 = ["בַּצּוֹנִין", "מוּתָּר."]) ∧
    (conforms true m ≠ conforms false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 13).take 5 = ["יָבוֹא", "עָלַי", "שֶׁלֹּא", "עָשִׂיתִי", "מִיָּמַיי."] ∧
     (words.drop 11).take 2 = ["בַּצּוֹנִין", "מוּתָּר."]) ∧
    (¬ ∃ f : Bool → Bool, ∀ h, f (conforms h false) = conforms h true) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,k⟩; have e := (k false).symm.trans (k true); contradiction

end Talmud.YirmeyahAndTheTemperatureOfTheWater
