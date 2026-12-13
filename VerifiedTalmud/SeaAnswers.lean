import VerifiedTalmud.Catalog
/-! 2:5:2. Parse the first word of each response following the repeated address by Moses. -/
namespace Talmud.SeaAnswers
open Catalog

def words : List String := ["הלכה:", "אַרְבַּע", "כִּיתִּים", "נַעֲשׂוּ", "אֲבוֹתֵינוּ", "עַל", "הַיָּם.", "אַחַת", "אוֹמֶרֶת.", "נִפּוֹל", "לַיָּם.", "וְאַחַת", "אוֹמֶרֶת.", "נַחֲזוֹר", "לְמִצְרַיִם.", "וְאַחַת", "אוֹמֶרֶת.", "נַעֲשֶׂה", "עִמָּהֶן", "מִלְחָמָה.", "וְאַחַת", "אוֹמֶרֶת.", "נְצַוֵוחַ", "כְּנֶגְדָּן.", "זוֹ", "שֶׁאָמְרָה.", "נִפּוֹל", "לַיָּם.", "אָמַר", "לָהֶן", "מֹשֶׁה.", "הִתְיַיצְּבוּ", "וּרְאוּ", "אֶת", "יְשׁוּעַת", "יי", "וגו׳.", "וְזוֹ", "שֶׁאָמְרָה.", "נַחֲזוֹר", "לְמִצְרַיִם.", "אָמַר", "לָהֶן", "מֹשֶׁה.", "כִּי", "אֶת", "אֲשֶׁר", "רְאִיתֶם", "אֶת", "מִצְרַיִם", "הַיּוֹם", "הַזֶּה", "וגו׳.", "וְזוֹ", "שֶׁאָמְרָה.", "נַעֲשֶׂה", "עִמָּהֶן", "מִלְחָמָה.", "אָמַר", "לָהֶן", "מֹשֶׁה.", "יי", "יִלָּחֵם", "לָכֶם.", "וְזוֹ", "שֶׁאָמְרָה.", "נְצַוֵוחַ", "כְּנֶגְדָּן.", "אָמַר", "לָהֶן", "מֹשֶׁה.", "וְאַתֶּם", "תַּחֲרִישׁוּן."]

def speaker (word : String) : Option Person :=
  if word = "מֹשֶׁה." then some «moses» else none
def hits (p : Person) := (List.range words.length).filter (fun i => words[i]?.bind speaker == some p)
def replies (p : Person) := (hits p).filterMap (fun i => words[i+1]?)
theorem addresses : hits «moses» = [30,43,60,70] := by decide
theorem order : replies «moses» = ["הִתְיַיצְּבוּ", "כִּי", "יי", "וְאַתֶּם"] := by decide
theorem four (j k : Nat) (h : j < 4) (g : k < 4) :
    (replies «moses»)[j]? = (replies «moses»)[k]? ↔ j = k := by
  rw [order]
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hj with rfl|rfl|rfl|rfl <;> rcases hk with rfl|rfl|rfl|rfl <;> decide

end Talmud.SeaAnswers
